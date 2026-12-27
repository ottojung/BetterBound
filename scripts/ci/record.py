"""Record an accepted submission on the data branch.

scripts/ci/submissions.py calls it for each accepted submission. It has write access to
the repository, so it never runs or compiles anything from the submission. It copies the
submitted program.scm and proof.lean byte for byte, applies the trusted ledger tool to the
signed verdict, and pushes one commit to the data branch. The verdict carries the program as
a file that an ordinary R5RS Scheme runs, which is stored as r5rs.scm. GitHub's signature on the
verdict is stored as signature.json, because the copy in the submitter's fork goes when the
fork does.
"""

import datetime
import decimal
import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
sys.path.append(os.path.join(os.path.dirname(__file__), ".."))
import check_data  # noqa: E402
import databranch as data  # noqa: E402
import made_with  # noqa: E402
import verify  # noqa: E402

E = os.environ
SERVER = E.get("GITHUB_SERVER_URL", "https://github.com")


def write_files(subdir, files, signature):
    os.makedirs(subdir)
    for name, content in files.items():
        with open(os.path.join(subdir, name), "wb") as f:
            f.write(content)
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
    led = data.ledger(problem) or {"submissions": []}
    return next((s for s in led["submissions"] if s["id"] in folders(sid, pr) and s["pr"] == pr), None)


def done(sub):
    return stored(sub["problem"], sub["id"], str(sub["pr"])) is not None


def name_on_boards(login, uid):
    """The login, with the account's number behind it if the login belonged to another
    account when it got on a board. A name can change hands, and points do not go with it."""
    taken = any(s["account"].lower() == login.lower() and s.get("accountId", uid) != uid
                for led in data.ledgers() for s in led["submissions"])
    return f"{login}#{uid}" if taken else login


def apply(problem, sid, files, signature, verdict, author, author_id, pr, checked_by, now):
    """Put one accepted submission on the board, in the current copy of the data
    branch, with its files. Returns the ledger entry. Doing it twice for one pull request
    changes nothing, so a run that stopped halfway can be repeated."""
    entry = stored(problem, sid, pr)
    if entry:
        return entry
    files_of = data.files(problem)
    sid = next(f for f in folders(sid, pr) if f not in files_of)
    subdir = data.path("submissions", problem, sid)
    write_files(subdir, files, signature)
    verdict_path = os.path.abspath("verdict-for-ledger.json")
    with open(verdict_path, "w") as f:
        json.dump(verdict, f)
    ledger_path = data.path("problems", problem, "ledger.json")
    os.makedirs(os.path.dirname(ledger_path), exist_ok=True)
    # The tool gets the ledger without its history, which it only passes on.
    before = data.ledger(problem) or {"submissions": []}
    rest_path = os.path.abspath("ledger-without-history.json")
    if os.path.exists(ledger_path):
        with open(rest_path, "w") as f:
            json.dump({**before, "submissions": []}, f)
    elif os.path.exists(rest_path):
        os.remove(rest_path)
    led = json.loads(data.ledger_tool(rest_path, verdict_path, name_on_boards(author, author_id), sid, pr, checked_by, now))
    entry = led["submissions"][-1]
    led["submissions"] = [*before["submissions"], entry]
    entry["accountId"] = author_id  # a login can change hands, this number cannot
    with open(ledger_path, "w") as f:
        json.dump(led, f, indent=1)
        f.write("\n")
    with open(os.path.join(subdir, "verdict.json"), "w") as f:
        json.dump(entry, f, indent=2)
        f.write("\n")
    data.build_index()
    # The other boards did not change. The website's build goes through all of them.
    bad = check_data.board(next(p for p in data.problems() if p["id"] == problem), data.ledger(problem), data.files(problem))
    if bad:
        raise ValueError(f"with this submission the records would not add up: {bad}")
    return entry


def short(bound):
    """A bound as people read it. The board has every digit."""
    if len(bound) <= 24:
        return bound
    num, _, den = bound.partition("/")
    return f"about {decimal.Decimal(num) / decimal.Decimal(den or 1):.6g}"


def announce(problem, author, entry, first, link):
    if first:
        body = (f"Accepted. This is the first program on `{problem}`, so its certified bound, **{short(entry['bound'])}**, "
                "is now the record to beat. The first one brings no points. Every step below it does.")
    elif entry["points"] != "0":
        body = (f"Accepted. The certified bound is **{short(entry['bound'])}**. The record was "
                f"{short(entry['recordBefore'])} and is now {short(entry['recordAfter'])}, so @{author} earns "
                f"**{short(entry['points'])}** {'point' if entry['points'] == '1' else 'points'} on `{problem}`.")
    else:
        body = (f"Accepted, but the certified bound {short(entry['bound'])} does not beat the "
                f"record of {short(entry['recordBefore'])}, so it earns no points and the record stays.")
    return body + f"\n\nRecorded in {link}. The website shows it within about ten minutes."


def credit(program):
    """What the board says the program was made with, or why it leaves a name out."""
    names, bad = made_with.read(program)
    said = " and ".join(f"{field} `{name}`" for field, name in names.items() if name)
    text = f"\n\nAs program.scm says, the board names the {said}." if said else ""
    if bad:
        text += (f"\n\nThe board leaves out program.scm's {' and '.join(bad)} {'line' if len(bad) == 1 else 'lines'}: {made_with.ALLOWED}. "
                 "This changes nothing about the result.")
    return text


def record(repo, sub, files):
    """Record one accepted submission, whose files are given by name. Returns what its pull
    request is told."""
    st, problem, sid, pr, author = sub["statement"], sub["problem"], sub["id"], str(sub["pr"]), sub["author"]
    verdict = {k: v for k, v in st["verdict"].items() if k != "r5rs"}
    if not verdict["accepted"] or verdict["problem"] != problem:
        raise ValueError("the verdict does not accept this submission")
    if verify.digests(files) != st["files"]:
        raise ValueError("the files are not the ones that were checked")
    before = stored(problem, sid, pr)
    if before:
        for name, content in files.items():
            if data.content(f"submissions/{problem}/{before['id']}/{name}") != content:
                return "This pull request was recorded already, with other files. Open a new one for these."
    verdict.update(lean=st["lean"], mathlib=st["mathlib"], exportSha256=st["exportSha256"], exportRun=st["run"])
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    checked_by = st["checkerCommit"]
    entry, sha = data.commit_and_push(
        lambda: apply(problem, sid, {**files, "r5rs.scm": st["verdict"]["r5rs"].encode()}, sub["signature"], verdict, author,
                      sub["author_id"], pr, checked_by, stamp),
        lambda e: f"Record {problem}/{e['id']} by {author}, bound {short(e['bound'])}",
        f"Pull request #{pr}, checked by main at {checked_by}.")
    link = f"{SERVER}/{repo}/commit/{sha}" if sha else f"{SERVER}/{repo}/tree/data/submissions/{problem}/{entry['id']}"
    first = data.ledger(problem)["submissions"][0]["id"] == entry["id"]
    renamed = "" if entry["id"] == sid else f" The name `{sid}` was taken, so it is stored as `{entry['id']}`."
    return (announce(problem, author, entry, first, link) + renamed
            + " This pull request is closed because the files now live on the `data` branch." + credit(files["program.scm"]))
