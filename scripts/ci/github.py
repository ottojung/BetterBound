"""Small helpers for calling the GitHub REST API from workflow steps."""

import json
import os
import sys
import time
import urllib.error
import urllib.request

API = os.environ.get("GITHUB_API_URL", "https://api.github.com")


# How long to wait in all for GitHub's request limits before giving up, in seconds.
MAX_WAIT = 900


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


def _open(req):
    """Send a request, waiting and trying again while GitHub's limits refuse it."""
    waited = 0
    for attempt in range(8):
        try:
            with urllib.request.urlopen(req, timeout=60) as resp:
                return resp.read()
        except urllib.error.HTTPError as err:
            err.body = err.read().decode(errors="replace")
            pause = wait_time(err, attempt)
            if pause is None or waited + pause > MAX_WAIT:
                print(f"GitHub answered {err.code}: {err.body[:300]}", file=sys.stderr)
                raise
            print(f"GitHub answered {err.code}; waiting {pause} s", file=sys.stderr)
            time.sleep(pause)
            waited += pause
        except urllib.error.URLError:
            if attempt >= 3:
                raise
            time.sleep(2 ** attempt)
    raise RuntimeError("GitHub kept refusing the request")


def call(method, path, body=None, token=None):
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
    raw = _open(req)
    return json.loads(raw) if raw else None


def raw_file(repo, path, ref, token=None):
    """The bytes of one file at one commit."""
    token = token or os.environ.get("GITHUB_TOKEN")
    req = urllib.request.Request(f"{API}/repos/{repo}/contents/{path}?ref={ref}")
    req.add_header("Accept", "application/vnd.github.raw")
    if token:
        req.add_header("Authorization", f"Bearer {token}")
    return _open(req)


def config(repo):
    """The submission settings in config/submissions.json, read from main as it
    is now, so that a rerun of an old check sees today's switch."""
    return json.loads(raw_file(repo, "config/submissions.json", "main"))


def set_output(name, value):
    """Set a step output."""
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
        f.write(f"{name}={value}\n")
