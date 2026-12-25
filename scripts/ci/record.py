"""Record an accepted submission on the data branch.

Runs with write access to the repository, so it never runs or compiles anything
from the submission. It copies the submitted file byte for byte, applies the
trusted ledger tool to the Check job's verdict, and pushes one commit to the data
branch. The Check job's verdict carries the certified program as R5RS text, which is
stored as program.scm next to the file.
"""

import base64
import datetime
import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
sys.path.append(os.path.join(os.path.dirname(__file__), ".."))
import databranch as data  # noqa: E402
import github  # noqa: E402
import made_with  # noqa: E402

E = os.environ
SERVER = E.get("GITHUB_SERVER_URL", "https://github.com")


def write_files(subdir, name, source, program):
    os.makedirs(subdir)
    with open(os.path.join(subdir, name), "wb") as f:
        f.write(source)
    with open(os.path.join(subdir, "program.scm"), "w", encoding="utf-8") as f:
        f.write(program)


def apply(problem, sid, name, source, program, verdict, author, pr, checked_by, now):
    """Put one accepted submission on the board, in the current copy of the data
    branch, with the submitted file under its own name: Submission.lean, or
    Submission.scm for a program without a proof. Returns the ledger entry, or False
    if the id is already taken."""
    if os.path.exists(data.path("submissions", problem, sid)):
        return False
    subdir = data.path("submissions", problem, sid)
    write_files(subdir, name, source, program)
    verdict_path = os.path.abspath("verdict-for-ledger.json")
    with open(verdict_path, "w") as f:
        json.dump(verdict, f)
    ledger_path = data.path("problems", problem, "ledger.json")
    os.makedirs(os.path.dirname(ledger_path), exist_ok=True)
    new = data.ledger_tool("apply", ledger_path, verdict_path, author, sid, pr, checked_by, now)
    with open(ledger_path, "w") as f:
        f.write(new)
    entry = json.loads(new)["submissions"][-1]
    with open(os.path.join(subdir, "verdict.json"), "w") as f:
        json.dump(entry, f, indent=2)
        f.write("\n")
    data.build_index()
    return entry


def announce(problem, pr, author, entry, link):
    if entry["points"] != "0":
        body = (f"Accepted. The certified bound is **{entry['bound']}**. The record was "
                f"{entry['recordBefore']} and is now {entry['recordAfter']}, so @{author} earns "
                f"**{entry['points']}** {'point' if entry['points'] == '1' else 'points'} on `{problem}`.")
    else:
        body = (f"Accepted, but the certified bound {entry['bound']} does not beat the "
                f"record of {entry['recordBefore']}, so it earns no points and the record stays.")
    return body + f"\n\nRecorded in {link}. The website shows it in a few minutes."


def credit(source):
    """What the board says the file was made with, or why it leaves a name out."""
    names, bad = made_with.read(source)
    said = " and ".join(f"{field} `{name}`" for field, name in names.items() if name)
    text = f"\n\nAs the file says, the board names the {said}." if said else ""
    if bad:
        text += (f"\n\nThe board leaves out the file's {' and '.join(bad)} {'line' if len(bad) == 1 else 'lines'}: {made_with.ALLOWED}. "
                 "This changes nothing about the result.")
    return text


def main():
    repo, pr, problem, sid = E["REPO"], E["PR"], E["PROBLEM"], E["ID"]
    verdict = json.loads(base64.b64decode(E["VERDICT_B64"]))
    if not verdict.get("accepted") or verdict.get("problem") != problem:
        sys.exit("the verdict does not accept this submission")
    program = verdict.pop("r5rs", None)
    if not program:
        sys.exit("the verdict carries no program")
    for key, name in [("lean", "LEAN_VERSION"), ("mathlib", "MATHLIB_REV"),
                      ("exportSha256", "EXPORT_SHA256"), ("exportRun", "EXPORT_RUN")]:
        if not E.get(name):
            sys.exit(f"{name} is not set")
        verdict[key] = E[name]
    source = github.raw_file(E["HEAD_REPO"], E["PATH_IN_PR"], E["HEAD_SHA"])
    name = os.path.basename(E["PATH_IN_PR"])
    author = E["AUTHOR"]
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    entry, sha = data.commit_and_push(
        lambda: apply(problem, sid, name, source, program, verdict, author, pr, E["CHECKED_BY"], now),
        lambda e: f"Record {problem}/{sid} by {author}, bound {e['bound']}",
        f"Pull request #{pr}, checked by main at {E['CHECKED_BY']}.")
    if entry is False:
        github.call("POST", f"/repos/{repo}/issues/{pr}/comments", {"body":
            f"The submission id `{sid}` is already used for `{problem}`. "
            "Please move the file to a folder with a new id."})
        sys.exit(1)
    link = f"{SERVER}/{repo}/commit/{sha}"
    body = announce(problem, pr, author, entry, link)
    body += " This pull request is closed because the files now live on the `data` branch."
    body += credit(source)
    github.call("POST", f"/repos/{repo}/issues/{pr}/comments", {"body": body})
    github.call("PATCH", f"/repos/{repo}/pulls/{pr}", {"state": "closed"})
    github.call("POST", f"/repos/{repo}/actions/workflows/pages.yml/dispatches", {"ref": "main"})


if __name__ == "__main__":
    main()
