"""Decide what a pull request submits, from GitHub's own list of its files.

A submission pull request adds exactly one file,
submissions/<problem>/<id>/Submission.lean, and changes nothing else.
Sets the outputs ok, reason, problem, id and path.
"""

import os
import re
import sys

sys.path.insert(0, os.path.dirname(__file__))
import github  # noqa: E402

PATTERN = re.compile(r"^submissions/([a-z0-9][a-z0-9-]{0,39})/([a-z0-9][a-z0-9-]{0,39})/Submission\.lean$")


def main():
    repo = os.environ["REPO"]
    pr = os.environ["PR"]
    files = github.call("GET", f"/repos/{repo}/pulls/{pr}/files?per_page=100")
    reason = None
    if len(files) != 1:
        reason = ("A submission adds exactly one file, "
                  "submissions/<problem>/<id>/Submission.lean, and nothing else. "
                  f"This pull request changes {len(files)} files.")
    else:
        f = files[0]
        m = PATTERN.match(f["filename"])
        if not m:
            reason = (f"The file {f['filename']} is not at submissions/<problem>/<id>/Submission.lean, "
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
    print(f"problem={m.group(1)} id={m.group(2)}")


if __name__ == "__main__":
    main()
