"""Small helpers for calling the GitHub REST API from workflow steps."""

import json
import os
import sys
import time
import urllib.error
import urllib.request

API = os.environ.get("GITHUB_API_URL", "https://api.github.com")


# How long to wait in all for GitHub's request limits before giving up, in seconds. What
# could not be done is done the next time the workflow runs.
MAX_WAIT = 60


class TooLarge(Exception):
    """A file is larger than the caller takes."""


class Busy(Exception):
    """GitHub's request limits are reached for longer than it is worth waiting."""


def wait_time(err, attempt):
    """Seconds to wait before trying a refused request again, or None if it should
    not be tried again. GitHub refuses with 403 or 429 when a request limit is
    reached, and says when to come back in Retry-After or X-RateLimit-Reset."""
    if err.code in (500, 502, 503, 504):
        return 2 ** attempt
    if err.code not in (403, 429):
        return None
    h = err.headers
    if h.get("Retry-After"):
        return int(h["Retry-After"])
    if h.get("X-RateLimit-Remaining") == "0" and h.get("X-RateLimit-Reset"):
        return max(1, int(h["X-RateLimit-Reset"]) - int(time.time()) + 1)
    if err.code == 429 or "secondary rate limit" in getattr(err, "body", ""):
        return 60 * (attempt + 1)
    return None


def _open(req, limit=None, tries=8, timeout=60):
    """Send a request, waiting and trying again while GitHub's limits refuse it. With a
    limit, never read more than that many bytes of the answer."""
    waited = 0
    for attempt in range(tries):
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                if limit is None:
                    return resp.read()
                answer = resp.read(limit + 1)
                if len(answer) > limit:
                    raise TooLarge()
                return answer
        except urllib.error.HTTPError as err:
            err.body = err.read().decode(errors="replace")
            pause = wait_time(err, attempt)
            if pause is None or waited + pause > MAX_WAIT or attempt == tries - 1:
                print(f"GitHub answered {err.code}: {err.body[:300]}", file=sys.stderr)
                if pause is not None and err.code in (403, 429):
                    raise Busy() from err
                raise
            print(f"GitHub answered {err.code}; waiting {pause} s", file=sys.stderr)
            time.sleep(pause)
            waited += pause
        except (urllib.error.URLError, TimeoutError):
            if attempt >= min(3, tries - 1):
                raise
            time.sleep(2 ** attempt)
    raise RuntimeError("GitHub kept refusing the request")


def call(method, path, body=None, token=None, **patience):
    """Call the REST API and return the decoded JSON answer (or None)."""
    token = token or os.environ.get("GITHUB_TOKEN")
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(API + path, data=data, method=method)
    req.add_header("Accept", "application/vnd.github+json")
    req.add_header("X-GitHub-Api-Version", "2022-11-28")
    if token:
        req.add_header("Authorization", f"Bearer {token}")
    if data is not None:
        req.add_header("Content-Type", "application/json")
    raw = _open(req, **patience)
    return json.loads(raw) if raw else None


def graphql(query, **variables):
    """Ask GitHub's GraphQL API, which can answer about a hundred pull requests at once.
    Returns the data, or None if GitHub could not work it out. If it could not work out a
    part, that part is null and `failed` is true."""
    try:
        answer = call("POST", "/graphql", {"query": query, "variables": variables}, tries=1, timeout=30)
    except (urllib.error.URLError, TimeoutError) as err:
        if getattr(err, "code", 500) < 500:
            raise
        return None
    if answer.get("errors"):
        print(f"GitHub's GraphQL API said: {json.dumps(answer['errors'])[:500]}", file=sys.stderr)
        if answer.get("data"):
            answer["data"]["failed"] = True
    return answer.get("data")


def requests_left():
    """How many REST requests this workflow has left in this hour. Asking is free."""
    return call("GET", "/rate_limit")["resources"]["core"]["remaining"]


def raw_file(repo, path, ref, token=None, limit=None):
    """The bytes of one file at one commit. Raises TooLarge past the limit."""
    token = token or os.environ.get("GITHUB_TOKEN")
    req = urllib.request.Request(f"{API}/repos/{repo}/contents/{path}?ref={ref}")
    req.add_header("Accept", "application/vnd.github.raw")
    if token:
        req.add_header("Authorization", f"Bearer {token}")
    return _open(req, limit)


def set_output(name, value):
    """Set a step output. A value never spans lines, so it cannot set another one."""
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
        f.write(f"{name}={' '.join(str(value).split())}\n")
