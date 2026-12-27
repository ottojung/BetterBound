"""Check that the records on the data branch add up.

    check_data.py DATA

DATA is a folder with the records or a git repository where the data branch is checked out (records.py).
Plays every problem's ledger again from its starting record, in the order the submissions
were recorded, and compares each record, award and balance with what the ledger says. It
also checks that every submission has its files, that no file is left without an entry, and
that index.json agrees with the ledgers. The website is only built from records that pass, so a damaged
data branch never replaces the published site. docs/implementation-notes.md says how to
bring good records back.
"""

import fractions
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from records import records  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
F = fractions.Fraction
sys.set_int_max_str_digits(0)  # sums of points can have any number of digits
# What is kept of a submission: its two files, the program as an R5RS file, and the ledger's entry.
FILES = {"program.scm", "proof.lean", "r5rs.scm", "verdict.json"}


def start(led):
    """The submission that a board starts from: the first one whose bound is the starting record. It earned
    nothing. None if there is no such submission, which is a mistake."""
    return next((s for s in led["submissions"] if s["bound"] == led["initialRecord"]), None)


def board(problem, led, files):
    """The mistakes in one problem's ledger. `files` has the names of each submission's files, by its id."""
    pid, bad = problem["id"], []

    def want(ok, what):
        if not ok:
            bad.append(f"{pid}: {what}")

    want(led["problem"] == pid, "the ledger names another problem")
    want(start(led), "no submission proves the starting record")
    record, balances, ids = F(led["initialRecord"]), {}, []
    for s in led["submissions"]:
        sid, bound = s["id"], F(s["bound"])
        v = s["verdict"]
        want(v["accepted"] is True and v["problem"] == pid, f"{sid} has no accepting verdict for this problem")
        want(F(v["bound"]) == bound, f"{sid} has another bound than its verdict")
        want(len(v["checkers"]) == 2, f"{sid} was not accepted by two proof checkers")
        want(F(s["recordBefore"]) == record, f"{sid} starts from another record than the one before it left")
        points = max(record - bound, 0)
        record = min(record, bound)
        want(F(s["points"]) == points and F(s["recordAfter"]) == record, f"{sid} has the wrong points or record")
        if points:
            balances[s["account"]] = balances.get(s["account"], 0) + points
        ids.append(sid)
        want(files.get(sid, set()) - {"signature.json"} == FILES, f"{sid} does not have its files")
    want(len(set(ids)) == len(ids), "an id is used twice")
    want(F(led["record"]) == record, "the record is not the lowest bound")
    want({b["account"]: F(b["points"]) for b in led["balances"]} == balances
         and len(led["balances"]) == len(balances), "the balances are not the sums of the points")
    want(F(led["issued"]) == sum(balances.values()), "the points issued do not add up")
    want(set(files) == set(ids), f"submissions without an entry or the other way round: {sorted(set(files) ^ set(ids))}")
    return bad


def check(data, problems):
    """The mistakes in all records, `data` being what `records` gives."""
    bad, index, files = [], {}, {}
    for name in data.names:
        kind, _, rest = name.partition("/")
        if kind == "problems":
            files.setdefault(rest.split("/")[0], {})
        elif kind == "submissions" and rest.count("/") < 2:
            bad.append(f"{name} belongs to no submission")
        elif kind == "submissions":
            pid, sid, file = rest.split("/", 2)
            files.setdefault(pid, {}).setdefault(sid, set()).add(file)
    bad += [f"{pid} has records and is no problem" for pid in sorted(files.keys() - {p["id"] for p in problems})]
    ledger = {f"problems/{p['id']}/ledger.json": p for p in problems}
    bad += [f"{p['id']}: there are submissions but no ledger" for name, p in ledger.items() if files.get(p["id"]) and name not in data.names]
    there = [name for name in ledger if name in data.names]
    for name, text in zip(there, data.many(there)):
        led, pid = json.loads(text), ledger[name]["id"]
        bad += board(ledger[name], led, files[pid])
        index[pid] = (led["record"], led["issued"], len(led["submissions"]))
    if "index.json" in data.names:
        for e in json.loads(next(data.many(["index.json"]))):
            if e["id"] in index and (e["record"], e["issued"], e["submissions"]) != index[e["id"]]:
                bad.append(f"{e['id']}: index.json does not agree with the ledger")
    return bad


def main():
    site = os.path.join(ROOT, "site")
    bad = check(records(sys.argv[1]), json.load(open(os.path.join(site, "problems.json")))
                + [c["problem"] for c in json.load(open(os.path.join(site, "closed.json")))])
    for b in bad:
        print(f"::error::{b}" if os.environ.get("GITHUB_ACTIONS") else f"FAIL {b}")
    print("the records add up" if not bad else f"{len(bad)} mistakes in the records")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
