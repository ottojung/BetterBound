"""Find the submission pull request behind a finished "Submission received" run, and decide
what it submits, from GitHub's own records rather than from the build.

A submission pull request adds exactly one file,
submissions/<problem>/<id>/Submission.lean, or Submission.scm for a program without a
proof, and changes nothing else.
Sets the outputs found, ok, reason, pr, author, author_id, head_repo,
head_repo_id, head_sha, problem,
id and path.

It also decides whether the submission is checked now or waits in the queue
(outputs queued and queue_reason): it waits while submissions are paused in
config/submissions.json on main, and while its author has already opened more
than perAccountPerDay pull requests in the last 24 hours. The repository's owner
has no daily limit. The Submission queue workflow checks waiting submissions
again later, oldest first.
"""

import datetime
import os
import re
import sys
import urllib.parse

sys.path.insert(0, os.path.dirname(__file__))
import github  # noqa: E402

PATTERN = re.compile(r"^submissions/([a-z0-9][a-z0-9-]{0,39})/([a-z0-9][a-z0-9-]{0,39})/Submission\.(lean|scm)")


def find_pull_request(repo, head_sha, head_repo):
    for page in range(1, 11):
        pulls = github.call("GET", f"/repos/{repo}/pulls?state=open&per_page=100&page={page}")
        for p in pulls:
            if p["head"]["sha"] == head_sha and (p["head"]["repo"] or {}).get("full_name") == head_repo:
                return p
        if len(pulls) < 100:
            return None
    return None


def opened_before(repo, author, created_at, since):
    """How many pull requests the author opened in the window, before this one."""
    q = f"repo:{repo} is:pr author:{author} created:>={since}"
    found = github.call("GET", "/search/issues?per_page=100&q=" + urllib.parse.quote(q))
    return sum(1 for item in found["items"] if item["created_at"] < created_at)


def queue_reason(repo, pr):
    """Why this submission waits, or None if it is checked now."""
    cfg = github.config(repo)
    if cfg.get("paused"):
        return ("Submissions are paused for a while, so this one waits in the queue. "
                "It is checked automatically once they resume; there is nothing to do.")
    author = pr["user"]["login"]
    if author.lower() == repo.split("/")[0].lower():
        return None
    limit = int(cfg["perAccountPerDay"])
    now = datetime.datetime.now(datetime.timezone.utc)
    since = (now - datetime.timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    if opened_before(repo, author, pr["created_at"], since) >= limit:
        return (f"Each account can have {limit} submissions checked a day, and @{author} "
                "has opened that many in the last 24 hours, so this one waits in the queue. "
                "It is checked automatically once a day has passed since the oldest of "
                "them; there is nothing to do.")
    return None


def main():
    repo = os.environ["REPO"]
    if os.environ.get("RUN_EVENT") != "pull_request":
        github.set_output("found", "false")
        print("not a pull request build")
        return
    pr = find_pull_request(repo, os.environ["HEAD_SHA"], os.environ["HEAD_REPO"])
    if pr is None:
        github.set_output("found", "false")
        print("no open pull request has this head commit")
        return
    github.set_output("found", "true")
    github.set_output("pr", str(pr["number"]))
    github.set_output("author", pr["user"]["login"])
    github.set_output("author_id", str(pr["user"]["id"]))
    github.set_output("head_repo", pr["head"]["repo"]["full_name"])
    github.set_output("head_repo_id", str(pr["head"]["repo"]["id"]))
    github.set_output("head_sha", pr["head"]["sha"])
    files = github.call("GET", f"/repos/{repo}/pulls/{pr['number']}/files?per_page=100")
    reason = None
    m = None
    if len(files) != 1:
        reason = ("A submission adds exactly one file, "
                  "submissions/<problem>/<id>/Submission.lean (or Submission.scm), and nothing else. "
                  f"This pull request changes {len(files)} files.")
    else:
        f = files[0]
        m = PATTERN.fullmatch(f["filename"])
        if not m:
            reason = ("The file is not at submissions/<problem>/<id>/Submission.lean (or Submission.scm), "
                      "where <problem> and <id> use lowercase letters, digits and dashes.")
        elif f["status"] != "added":
            reason = "A submission adds a new file; it does not change an existing one."
    if reason:
        github.set_output("ok", "false")
        github.set_output("reason", reason)
        print(reason)
        return
    github.set_output("ok", "true")
    why = queue_reason(repo, pr)
    github.set_output("queued", "true" if why else "false")
    github.set_output("queue_reason", why or "")
    if why:
        print(why)
    github.set_output("problem", m.group(1))
    github.set_output("id", m.group(2))
    github.set_output("path", files[0]["filename"])
    print(f"pr={pr['number']} problem={m.group(1)} id={m.group(2)}")


if __name__ == "__main__":
    main()
