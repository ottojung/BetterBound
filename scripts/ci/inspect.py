"""Find the submission pull request behind a finished Submission build, and decide
what it submits, from GitHub's own records rather than from the build.

A submission pull request adds exactly one file,
submissions/<problem>/<id>/Submission.lean, and changes nothing else.
Sets the outputs found, ok, reason, pr, author, head_repo, head_sha, problem,
id and path.
"""

import os
import re
import sys

sys.path.insert(0, os.path.dirname(__file__))
import github  # noqa: E402

PATTERN = re.compile(r"^submissions/([a-z0-9][a-z0-9-]{0,39})/([a-z0-9][a-z0-9-]{0,39})/Submission\.lean$")


def find_pull_request(repo, head_sha, head_repo):
    for page in range(1, 11):
        pulls = github.call("GET", f"/repos/{repo}/pulls?state=open&per_page=100&page={page}")
        for p in pulls:
            if p["head"]["sha"] == head_sha and (p["head"]["repo"] or {}).get("full_name") == head_repo:
                return p
        if len(pulls) < 100:
            return None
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
    github.set_output("head_repo", pr["head"]["repo"]["full_name"])
    github.set_output("head_sha", pr["head"]["sha"])
    files = github.call("GET", f"/repos/{repo}/pulls/{pr['number']}/files?per_page=100")
    reason = None
    m = None
    if len(files) != 1:
        reason = ("A submission adds exactly one file, "
                  "submissions/<problem>/<id>/Submission.lean, and nothing else. "
                  f"This pull request changes {len(files)} files.")
    else:
        f = files[0]
        m = PATTERN.match(f["filename"])
        if not m:
            reason = ("The file is not at submissions/<problem>/<id>/Submission.lean, "
                      "where <problem> and <id> use lowercase letters, digits and dashes.")
        elif f["status"] != "added":
            reason = "A submission adds a new file; it does not change an existing one."
    if reason:
        github.set_output("ok", "false")
        github.set_output("reason", reason)
        print(reason)
        return
    github.set_output("ok", "true")
    github.set_output("problem", m.group(1))
    github.set_output("id", m.group(2))
    github.set_output("path", files[0]["filename"])
    print(f"pr={pr['number']} problem={m.group(1)} id={m.group(2)}")


if __name__ == "__main__":
    main()
