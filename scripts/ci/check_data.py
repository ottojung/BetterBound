"""Check that the records on the data branch add up.

    check_data.py DATA_DIR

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

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
F = fractions.Fraction
sys.set_int_max_str_digits(0)  # sums of points can have any number of digits
# What is kept of a submission: its two files, the program as an R5RS file, and the ledger's entry.
FILES = {"program.scm", "proof.lean", "r5rs.scm", "verdict.json"}


def ledger(problem, led, folder):
    """The mistakes in one problem's ledger."""
    pid, bad = problem["id"], []

    def want(ok, what):
        if not ok:
            bad.append(f"{pid}: {what}")

    want(led["problem"] == pid, "the ledger names another problem")
    # A better proof can lower the starting bound later. The board keeps its own start.
    want(F(led["initialRecord"]) >= F(problem["initialRecord"]), "the ledger starts below the starting program")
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
        files = set(os.listdir(os.path.join(folder, sid))) if os.path.isdir(os.path.join(folder, sid)) else set()
        want(files - {"signature.json"} == FILES, f"{sid} does not have its files")
    want(len(set(ids)) == len(ids), "an id is used twice")
    want(F(led["record"]) == record, "the record is not the lowest bound")
    want({b["account"]: F(b["points"]) for b in led["balances"]} == balances
         and len(led["balances"]) == len(balances), "the balances are not the sums of the points")
    want(F(led["issued"]) == sum(balances.values()), "the points issued do not add up")
    stored = set(os.listdir(folder)) if os.path.isdir(folder) else set()
    want(stored == set(ids), f"submissions without an entry or the other way round: {sorted(stored ^ set(ids))}")
    return bad


def check(root, problems):
    bad, index = [], {}
    known = {p["id"] for p in problems}
    for kind in ("problems", "submissions"):
        folder = os.path.join(root, kind)
        for pid in sorted(set(os.listdir(folder) if os.path.isdir(folder) else []) - known):
            bad.append(f"{kind}/{pid} belongs to no problem")
    for p in problems:
        path = os.path.join(root, "problems", p["id"], "ledger.json")
        folder = os.path.join(root, "submissions", p["id"])
        if os.path.exists(path):
            led = json.load(open(path))
            bad += ledger(p, led, folder)
            index[p["id"]] = (led["record"], led["issued"], len(led["submissions"]))
        else:
            if os.path.isdir(folder) and os.listdir(folder):
                bad.append(f"{p['id']}: there are submissions but no ledger")
    path = os.path.join(root, "index.json")
    if os.path.exists(path):
        for e in json.load(open(path)):
            if e["id"] in index and (e["record"], e["issued"], e["submissions"]) != index[e["id"]]:
                bad.append(f"{e['id']}: index.json does not agree with the ledger")
    return bad


def main():
    site = os.path.join(ROOT, "site")
    bad = check(sys.argv[1], json.load(open(os.path.join(site, "problems.json")))
                + [c["problem"] for c in json.load(open(os.path.join(site, "closed.json")))])
    for b in bad:
        print(f"::error::{b}" if os.environ.get("GITHUB_ACTIONS") else f"FAIL {b}")
    print("the records add up" if not bad else f"{len(bad)} mistakes in the records")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
