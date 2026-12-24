"""Release or discard a result held for review (see record.py).

Run by the "Release a held result" workflow, which only people with write access
to the repository can start. With DECISION=release the held submission goes on
the board as if it had just been accepted: the ledger is applied now, against
the record as it stands now. With DECISION=discard it is removed. Either way
the submitter's pull request gets a comment.
"""

import datetime
import json
import os
import re
import shutil
import sys

sys.path.insert(0, os.path.dirname(__file__))
import databranch as data  # noqa: E402
import github  # noqa: E402
import record  # noqa: E402

E = os.environ
SERVER = E.get("GITHUB_SERVER_URL", "https://github.com")


def record_id_ok(s):
    return bool(re.fullmatch(r"[a-z0-9][a-z0-9-]{0,39}", s))


def main():
    repo, problem, sid, decision = E["REPO"], E["PROBLEM"], E["ID"], E["DECISION"]
    note = E.get("NOTE", "").strip()
    if not (record_id_ok(problem) and record_id_ok(sid)):
        sys.exit("the problem and id use lowercase letters, digits and dashes")
    if decision not in ("release", "discard"):
        sys.exit("DECISION must be release or discard")
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    found = {}

    def change():
        held_dir = data.path("held", problem, sid)
        if not os.path.isdir(held_dir):
            return False
        held = json.load(open(os.path.join(held_dir, "held.json")))
        found.update(held)
        if decision == "release":
            source = open(os.path.join(held_dir, "Submission.lean"), "rb").read()
            program = open(os.path.join(held_dir, "program.scm"), encoding="utf-8").read()
            shutil.rmtree(held_dir)
            entry = record.apply(problem, sid, source, program, held["verdict"],
                                 held["account"], held["pr"], held["checkedBy"], now)
            if entry is False:
                sys.exit(f"submissions/{problem}/{sid} already exists")
            return entry
        shutil.rmtree(held_dir)
        data.build_index()
        return {}

    who = E.get("ACTOR", "a maintainer")
    entry, sha = data.commit_and_push(
        change,
        (lambda e: f"Release {problem}/{sid} after review, bound {e['bound']}")
        if decision == "release" else f"Discard the held result {problem}/{sid}",
        f"Decided by {who}." + (f" {note}" if note else ""))
    if entry is False:
        sys.exit(f"nothing is held at held/{problem}/{sid}")
    pr, author = found["pr"], found["account"]
    link = f"{SERVER}/{repo}/commit/{sha}"
    if decision == "release":
        body = "A person has looked at this result and released it. " + record.announce(
            problem, pr, author, entry, link)
    else:
        body = ("A person has looked at this result and it will not be recorded."
                + (f" {note}" if note else "") + f" Removed in {link}.")
    github.call("POST", f"/repos/{repo}/issues/{pr}/comments", {"body": body})
    github.call("POST", f"/repos/{repo}/actions/workflows/pages.yml/dispatches", {"ref": "main"})


if __name__ == "__main__":
    main()
