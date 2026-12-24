"""Add program.scm to accepted submissions recorded before the checker wrote it.

Runs in the "Add program files" workflow, with write access to the data branch.
Like the recording job, it never runs or compiles anything from a submission.
For each submission of an open problem that has no program.scm, it downloads
the text form that job A wrote at the time (the build run in its verdict's
exportRun), checks that the file's SHA-256 is the one in the verdict, checks it
again with the current bb-check, and stores the R5RS text from that verdict when
it accepts with the same bound. Ledgers and verdicts are not changed.
"""

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(__file__))
for _k in ("PR", "PROBLEM", "ID"):
    os.environ.setdefault(_k, "")
from record import DATA_DIR, MAIN_DIR, fetch_data_branch, git  # noqa: E402


def main():
    fetch_data_branch()
    problems = json.load(open(os.path.join(MAIN_DIR, "site", "problems.json")))
    added = []
    for p in problems:
        if p["closed"]:
            continue  # earlier languages: their programs are not R5RS
        root = os.path.join(DATA_DIR, "submissions", p["id"])
        if not os.path.isdir(root):
            continue
        for sid in sorted(os.listdir(root)):
            sub = os.path.join(root, sid)
            if os.path.exists(os.path.join(sub, "program.scm")):
                continue
            entry = json.load(open(os.path.join(sub, "verdict.json")))
            v = entry.get("verdict", entry)
            run = re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+/actions/runs/(\d+)",
                               v.get("exportRun", ""))
            if not run:
                print(f"skip {p['id']}/{sid}: no build run recorded")
                continue
            with tempfile.TemporaryDirectory() as d:
                got = subprocess.run(["gh", "run", "download", run.group(1), "-R", os.environ["REPO"],
                                      "-n", "submission-export", "-D", d])
                path = os.path.join(d, "submission.json")
                if got.returncode != 0 or not os.path.exists(path):
                    print(f"skip {p['id']}/{sid}: the text form is no longer available")
                    continue
                if hashlib.sha256(open(path, "rb").read()).hexdigest() != v.get("exportSha256"):
                    print(f"skip {p['id']}/{sid}: the text form does not match the recorded fingerprint")
                    continue
                out = subprocess.run(["lake", "env", ".lake/build/bin/bb-check", p["id"], path],
                                     cwd=MAIN_DIR, capture_output=True, text=True, check=True)
            new = json.loads(out.stdout)
            same = (new.get("accepted") and new.get("num") == v.get("num")
                    and new.get("den") == v.get("den"))
            if not same or not new.get("r5rs"):
                print(f"skip {p['id']}/{sid}: the checker now says {new.get('reason')}")
                continue
            with open(os.path.join(sub, "program.scm"), "w", encoding="utf-8") as f:
                f.write(new["r5rs"])
            added.append(f"{p['id']}/{sid}")
            print(f"added {p['id']}/{sid}")
    if not added:
        print("nothing to add")
        return
    git("add", "-A")
    git("commit", "-q", "-m", "Add the Scheme files of " + ", ".join(added),
        "-m", f"Written by bb-check at main {os.environ.get('CHECKED_BY', '')} from the text "
        "forms recorded with each submission.")
    if git("push", "-q", "origin", "data", check=False).returncode != 0:
        sys.exit("the data branch moved; run the workflow again")


if __name__ == "__main__":
    main()
