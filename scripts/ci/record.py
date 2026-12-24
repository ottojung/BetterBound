"""Job C: record an accepted submission on the data branch.

Runs with write access to the repository, so it never runs or compiles anything
from the submission. It copies the submitted file byte for byte, applies the
trusted ledger tool to job B's verdict, and pushes one commit to the data
branch. Job B's verdict carries the certified program as R5RS text, which is
stored as program.scm next to the file. If the push is refused because another submission was recorded first, it
starts again from the newer data branch, so no record is lost or applied twice.
"""

import base64
import datetime
import json
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(__file__))
import github  # noqa: E402

E = os.environ
REPO, PR, PROBLEM, ID = E["REPO"], E["PR"], E["PROBLEM"], E["ID"]
MAIN_DIR = os.path.abspath(E.get("MAIN_DIR", "main"))
DATA_DIR = os.path.abspath("data")
SERVER = E.get("GITHUB_SERVER_URL", "https://github.com")


def git(*args, check=True, capture=False):
    return subprocess.run(["git", "-C", DATA_DIR, *args], check=check,
                          capture_output=capture, text=True)


def fetch_data_branch():
    """Make DATA_DIR the current tip of the data branch, or a new empty one."""
    url = f"https://x-access-token:{E['GITHUB_TOKEN']}@github.com/{REPO}.git"
    if not os.path.isdir(DATA_DIR):
        subprocess.run(["git", "init", "-q", DATA_DIR], check=True)
        git("remote", "add", "origin", url)
        git("config", "user.name", "github-actions[bot]")
        git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    found = git("fetch", "-q", "origin", "data", check=False).returncode == 0
    if found:
        git("checkout", "-q", "-B", "data", "FETCH_HEAD")
        git("reset", "-q", "--hard", "FETCH_HEAD")
        git("clean", "-qfdx")
    else:
        git("checkout", "-q", "--orphan", "data")
        git("rm", "-rqf", "--ignore-unmatch", ".")
        with open(os.path.join(DATA_DIR, "README.md"), "w") as f:
            f.write("# Better Bound records\n\nThis branch is written only by the "
                    "recording job of the Submission workflow on main. Every commit "
                    "records one accepted submission.\n")
    return found


def ledger_tool(*args):
    out = subprocess.run(["lake", "exe", "bb-ledger", *args], cwd=MAIN_DIR,
                         check=True, capture_output=True, text=True)
    return out.stdout


def build_index():
    problems = json.load(open(os.path.join(MAIN_DIR, "site", "problems.json")))
    index = []
    for p in problems:
        path = os.path.join(DATA_DIR, "problems", p["id"], "ledger.json")
        if os.path.exists(path):
            led = json.load(open(path))
            index.append({"id": p["id"], "record": led["record"],
                          "issued": led["issued"], "submissions": len(led["submissions"])})
        else:
            index.append({"id": p["id"], "record": p["initialRecord"],
                          "issued": "0", "submissions": 0})
    with open(os.path.join(DATA_DIR, "index.json"), "w") as f:
        json.dump(index, f, indent=2)
        f.write("\n")


def record_once(source, program, verdict_path, author, now):
    """Apply the submission on top of the current data branch. Returns the
    ledger entry, or None if the id is already taken."""
    fetch_data_branch()
    subdir = os.path.join(DATA_DIR, "submissions", PROBLEM, ID)
    if os.path.exists(subdir):
        return None
    os.makedirs(subdir)
    with open(os.path.join(subdir, "Submission.lean"), "wb") as f:
        f.write(source)
    with open(os.path.join(subdir, "program.scm"), "w", encoding="utf-8") as f:
        f.write(program)
    ledger_path = os.path.join(DATA_DIR, "problems", PROBLEM, "ledger.json")
    os.makedirs(os.path.dirname(ledger_path), exist_ok=True)
    new = ledger_tool("apply", ledger_path, verdict_path, author, ID, PR, E["CHECKED_BY"], now)
    with open(ledger_path, "w") as f:
        f.write(new)
    entry = json.loads(new)["submissions"][-1]
    with open(os.path.join(subdir, "verdict.json"), "w") as f:
        json.dump(entry, f, indent=2)
        f.write("\n")
    build_index()
    git("add", "-A")
    git("commit", "-q", "-m", f"Record {PROBLEM}/{ID} by {author}, bound {entry['bound']}",
        "-m", f"Pull request #{PR}, checked by main at {E['CHECKED_BY']}.")
    return entry


def main():
    verdict = json.loads(base64.b64decode(E["VERDICT_B64"]))
    if not verdict.get("accepted") or verdict.get("problem") != PROBLEM:
        sys.exit("the verdict does not accept this submission")
    program = verdict.pop("r5rs", None)
    if not program:
        sys.exit("the verdict carries no program")
    for key, name in [("lean", "LEAN_VERSION"), ("mathlib", "MATHLIB_REV"),
                      ("exportSha256", "EXPORT_SHA256"), ("exportRun", "EXPORT_RUN")]:
        if not E.get(name):
            sys.exit(f"{name} is not set")
        verdict[key] = E[name]
    verdict_path = os.path.abspath("verdict.json")
    with open(verdict_path, "w") as f:
        json.dump(verdict, f)
    source = github.raw_file(E["HEAD_REPO"], E["PATH_IN_PR"], E["HEAD_SHA"])
    author = E["AUTHOR"]
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    for attempt in range(20):
        entry = record_once(source, program, verdict_path, author, now)
        if entry is None:
            github.call("POST", f"/repos/{REPO}/issues/{PR}/comments", {"body":
                f"The submission id `{ID}` is already used for `{PROBLEM}`. "
                "Please move the file to a folder with a new id."})
            sys.exit(1)
        if git("push", "-q", "origin", "data", check=False).returncode == 0:
            break
        time.sleep(2 + attempt)
    else:
        sys.exit("could not push to the data branch")
    sha = git("rev-parse", "HEAD", capture=True).stdout.strip()
    link = f"{SERVER}/{REPO}/commit/{sha}"
    if entry["points"] != "0":
        body = (f"Accepted. The certified bound is **{entry['bound']}**. The record was "
                f"{entry['recordBefore']} and is now {entry['recordAfter']}, so @{author} earns "
                f"**{entry['points']}** {'point' if entry['points'] == '1' else 'points'} on `{PROBLEM}`.")
    else:
        body = (f"Accepted, but the certified bound {entry['bound']} does not beat the "
                f"record of {entry['recordBefore']}, so it earns no points and the record stays.")
    body += (f"\n\nRecorded in {link}. The website shows it in a few minutes. "
             "This pull request is closed because the files now live on the `data` branch.")
    github.call("POST", f"/repos/{REPO}/issues/{PR}/comments", {"body": body})
    github.call("PATCH", f"/repos/{REPO}/pulls/{PR}", {"state": "closed"})
    github.call("POST", f"/repos/{REPO}/actions/workflows/pages.yml/dispatches", {"ref": "main"})


if __name__ == "__main__":
    main()
