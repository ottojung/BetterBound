"""Record an accepted submission on the data branch.

scripts/ci/submissions.py calls it for each accepted submission. It has write access to
the repository, so it never runs or compiles anything from the submission. It copies the
submitted file byte for byte, applies the trusted ledger tool to the signed verdict, and
pushes one commit to the data branch. The verdict carries the certified program as R5RS
text, which is stored as program.scm next to the file.
"""

import datetime
import hashlib
import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
sys.path.append(os.path.join(os.path.dirname(__file__), ".."))
import databranch as data  # noqa: E402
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
    if the id is already taken. Doing it twice for one pull request changes nothing, so
    a run that stopped halfway can be repeated."""
    subdir = data.path("submissions", problem, sid)
    if os.path.exists(subdir):
        with open(os.path.join(subdir, "verdict.json")) as f:
            entry = json.load(f)
        return entry if (entry["pr"], entry["account"]) == (pr, author) else False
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


def announce(problem, author, entry, link):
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


def record(repo, sub, source):
    """Record one accepted submission. Returns what its pull request is told."""
    st, problem, sid, pr, author = sub["statement"], sub["problem"], sub["id"], str(sub["pr"]), sub["author"]
    verdict = {k: v for k, v in st["verdict"].items() if k != "r5rs"}
    if not verdict["accepted"] or verdict["problem"] != problem:
        raise ValueError("the verdict does not accept this submission")
    if hashlib.sha256(source).hexdigest() != st["submissionSha256"]:
        raise ValueError("the file is not the one that was checked")
    verdict.update(lean=st["lean"], mathlib=st["mathlib"], exportSha256=st["exportSha256"], exportRun=st["run"])
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    checked_by = st["checkerCommit"]
    entry, sha = data.commit_and_push(
        lambda: apply(problem, sid, os.path.basename(sub["path"]), source, st["verdict"]["r5rs"], verdict,
                      author, pr, checked_by, stamp),
        lambda e: f"Record {problem}/{sid} by {author}, bound {e['bound']}",
        f"Pull request #{pr}, checked by main at {checked_by}.")
    if entry is False:
        return (f"The submission id `{sid}` is already used for `{problem}`, so this is not recorded. "
                "Move the file to a folder with a new id, and open a new pull request with it.")
    link = f"{SERVER}/{repo}/commit/{sha}" if sha else f"{SERVER}/{repo}/tree/data/submissions/{problem}/{sid}"
    return (announce(problem, author, entry, link)
            + " This pull request is closed because the files now live on the `data` branch." + credit(source))
