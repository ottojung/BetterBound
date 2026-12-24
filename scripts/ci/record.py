"""Job C: record an accepted submission on the data branch.

Runs with write access to the repository, so it never runs or compiles anything
from the submission. It copies the submitted file byte for byte, applies the
trusted ledger tool to job B's verdict, and pushes one commit to the data
branch. Job B's verdict carries the certified program as R5RS text, which is
stored as program.scm next to the file.

A problem whose registry entry sets holdForReview keeps an accepted result
under held/<problem>/<id>/ instead: the ledger does not change and nothing is
announced until a person releases it with the "Release a held result" workflow
(release.py).
"""

import base64
import datetime
import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
import databranch as data  # noqa: E402
import github  # noqa: E402

E = os.environ
SERVER = E.get("GITHUB_SERVER_URL", "https://github.com")


def taken(problem, sid):
    return (os.path.exists(data.path("submissions", problem, sid))
            or os.path.exists(data.path("held", problem, sid)))


def write_files(subdir, source, program):
    os.makedirs(subdir)
    with open(os.path.join(subdir, "Submission.lean"), "wb") as f:
        f.write(source)
    with open(os.path.join(subdir, "program.scm"), "w", encoding="utf-8") as f:
        f.write(program)


def apply(problem, sid, source, program, verdict, author, pr, checked_by, now):
    """Put one accepted submission on the board, in the current copy of the data
    branch. Returns the ledger entry, or False if the id is already taken."""
    if os.path.exists(data.path("submissions", problem, sid)):
        return False
    subdir = data.path("submissions", problem, sid)
    write_files(subdir, source, program)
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


def hold(problem, sid, source, program, verdict, author, pr, checked_by, now):
    """Keep an accepted submission aside for a person to look at."""
    if taken(problem, sid):
        return False
    subdir = data.path("held", problem, sid)
    write_files(subdir, source, program)
    held = {"account": author, "pr": pr, "checkedBy": checked_by, "heldAt": now,
            "verdict": verdict}
    with open(os.path.join(subdir, "held.json"), "w") as f:
        json.dump(held, f, indent=2)
        f.write("\n")
    data.build_index()
    return held


def announce(problem, pr, author, entry, link):
    if entry["points"] != "0":
        body = (f"Accepted. The certified bound is **{entry['bound']}**. The record was "
                f"{entry['recordBefore']} and is now {entry['recordAfter']}, so @{author} earns "
                f"**{entry['points']}** {'point' if entry['points'] == '1' else 'points'} on `{problem}`.")
    else:
        body = (f"Accepted, but the certified bound {entry['bound']} does not beat the "
                f"record of {entry['recordBefore']}, so it earns no points and the record stays.")
    return body + f"\n\nRecorded in {link}. The website shows it in a few minutes."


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
    author = E["AUTHOR"]
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    info = next(p for p in data.problems() if p["id"] == problem)
    held = bool(info.get("holdForReview"))
    step = hold if held else apply
    entry, sha = data.commit_and_push(
        lambda: step(problem, sid, source, program, verdict, author, pr, E["CHECKED_BY"], now),
        (lambda e: f"Hold {problem}/{sid} by {author} for review, bound {verdict['num']}/{verdict['den']}")
        if held else (lambda e: f"Record {problem}/{sid} by {author}, bound {e['bound']}"),
        f"Pull request #{pr}, checked by main at {E['CHECKED_BY']}.")
    if entry is False:
        github.call("POST", f"/repos/{repo}/issues/{pr}/comments", {"body":
            f"The submission id `{sid}` is already used for `{problem}`. "
            "Please move the file to a folder with a new id."})
        sys.exit(1)
    link = f"{SERVER}/{repo}/commit/{sha}"
    if held:
        body = ("Accepted by both proof checkers. Results on this problem wait for a person "
                "to look at them before they change the record or earn points, so nothing "
                f"is announced yet. The files are kept in {link}. You will get a comment "
                "here once it has been looked at.")
    else:
        body = announce(problem, pr, author, entry, link)
    body += " This pull request is closed because the files now live on the `data` branch."
    github.call("POST", f"/repos/{repo}/issues/{pr}/comments", {"body": body})
    github.call("PATCH", f"/repos/{repo}/pulls/{pr}", {"state": "closed"})
    github.call("POST", f"/repos/{repo}/actions/workflows/pages.yml/dispatches", {"ref": "main"})


if __name__ == "__main__":
    main()
