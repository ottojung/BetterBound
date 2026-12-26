"""Record an accepted submission on the data branch.

scripts/ci/submissions.py calls it for each accepted submission. It has write access to
the repository, so it never runs or compiles anything from the submission. It copies the
submitted file byte for byte, applies the trusted ledger tool to the signed verdict, and
pushes one commit to the data branch. The verdict carries the certified program as R5RS
text, which is stored as program.scm next to the file. GitHub's signature on the verdict is
stored as signature.json, because the copy in the submitter's fork goes when the fork does.
"""

import datetime
import hashlib
import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
sys.path.append(os.path.join(os.path.dirname(__file__), ".."))
import check_data  # noqa: E402
import databranch as data  # noqa: E402
import made_with  # noqa: E402

E = os.environ
SERVER = E.get("GITHUB_SERVER_URL", "https://github.com")


def write_files(subdir, name, source, program, signature):
    os.makedirs(subdir)
    with open(os.path.join(subdir, name), "wb") as f:
        f.write(source)
    with open(os.path.join(subdir, "program.scm"), "w", encoding="utf-8") as f:
        f.write(program)
    if signature is None:
        print("::warning::GitHub's signature is missing, so this record is stored without it")
        return
    with open(os.path.join(subdir, "signature.json"), "w") as f:
        json.dump(signature, f)
        f.write("\n")


def folders(sid, pr):
    """Where a submission is stored: under its own id, or if somebody has that id already,
    with a dot and its pull request's number behind it. Nobody can ask for an id with a dot."""
    return sid, f"{sid}.{pr}"


def stored(problem, sid, pr):
    """The entry of a submission that is on the board already, or None."""
    for folder in folders(sid, pr):
        path = data.path("submissions", problem, folder, "verdict.json")
        if os.path.exists(path):
            with open(path) as f:
                entry = json.load(f)
            if entry["pr"] == pr:
                return entry
    return None


def done(sub):
    return stored(sub["problem"], sub["id"], str(sub["pr"])) is not None


def name_on_boards(login, uid):
    """The login, with the account's number behind it if the login belonged to another
    account when it got on a board. A name can change hands, and points do not go with it."""
    taken = any(s["account"].lower() == login.lower() and s.get("accountId", uid) != uid
                for led in data.ledgers() for s in led["submissions"])
    return f"{login}#{uid}" if taken else login


def apply(problem, sid, name, source, program, signature, verdict, author, author_id, pr, checked_by, now):
    """Put one accepted submission on the board, in the current copy of the data
    branch, with the submitted file under its own name: Submission.lean, or
    Submission.scm for a program without a proof. Returns the ledger entry. Doing it twice
    for one pull request changes nothing, so a run that stopped halfway can be repeated."""
    entry = stored(problem, sid, pr)
    if entry:
        return entry
    sid = next(f for f in folders(sid, pr) if not os.path.exists(data.path("submissions", problem, f)))
    subdir = data.path("submissions", problem, sid)
    write_files(subdir, name, source, program, signature)
    verdict_path = os.path.abspath("verdict-for-ledger.json")
    with open(verdict_path, "w") as f:
        json.dump(verdict, f)
    ledger_path = data.path("problems", problem, "ledger.json")
    os.makedirs(os.path.dirname(ledger_path), exist_ok=True)
    led = json.loads(data.ledger_tool("apply", ledger_path, verdict_path, name_on_boards(author, author_id), sid, pr, checked_by, now))
    entry = led["submissions"][-1]
    entry["accountId"] = author_id  # a login can change hands, this number cannot
    with open(ledger_path, "w") as f:
        json.dump(led, f, indent=1)
        f.write("\n")
    with open(os.path.join(subdir, "verdict.json"), "w") as f:
        json.dump(entry, f, indent=2)
        f.write("\n")
    data.build_index()
    bad = check_data.check(data.DATA_DIR, data.boards())
    if bad:
        raise ValueError(f"with this submission the records would not add up: {bad}")
    return entry


def announce(problem, author, entry, link):
    if entry["points"] != "0":
        body = (f"Accepted. The certified bound is **{entry['bound']}**. The record was "
                f"{entry['recordBefore']} and is now {entry['recordAfter']}, so @{author} earns "
                f"**{entry['points']}** {'point' if entry['points'] == '1' else 'points'} on `{problem}`.")
    else:
        body = (f"Accepted, but the certified bound {entry['bound']} does not beat the "
                f"record of {entry['recordBefore']}, so it earns no points and the record stays.")
    return body + f"\n\nRecorded in {link}. The website shows it within about ten minutes."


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
    before = stored(problem, sid, pr)
    if before:
        with open(data.path("submissions", problem, before["id"], os.path.basename(sub["path"])), "rb") as f:
            if f.read() != source:
                return "This pull request was recorded already, with another file. Open a new one for this file."
    verdict.update(lean=st["lean"], mathlib=st["mathlib"], exportSha256=st["exportSha256"], exportRun=st["run"])
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    checked_by = st["checkerCommit"]
    entry, sha = data.commit_and_push(
        lambda: apply(problem, sid, os.path.basename(sub["path"]), source, st["verdict"]["r5rs"], sub["signature"], verdict,
                      author, sub["author_id"], pr, checked_by, stamp),
        lambda e: f"Record {problem}/{e['id']} by {author}, bound {e['bound']}",
        f"Pull request #{pr}, checked by main at {checked_by}.")
    link = f"{SERVER}/{repo}/commit/{sha}" if sha else f"{SERVER}/{repo}/tree/data/submissions/{problem}/{entry['id']}"
    renamed = "" if entry["id"] == sid else f" The name `{sid}` was taken, so it is stored as `{entry['id']}`."
    return (announce(problem, author, entry, link) + renamed
            + " This pull request is closed because the files now live on the `data` branch." + credit(source))
