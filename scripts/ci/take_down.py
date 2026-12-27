"""Take a false record off a board, as if it had never been there.

    python3 scripts/ci/take_down.py DATA_DIR PROBLEM SUBMISSION

DATA_DIR is a checkout of the data branch, with all its files. Every other result on the board is judged again
in the order in which they came: its points, the record before and after it, and the
balances. Then commit with the reason in the message, which makes it public, and push. If
the checker let the record through, repair the checker first: its pull request can be
opened again, and is then checked by the new one.

If it is the submission that the board starts from, the oldest one that is left takes its place. A
board on which none is left has no record until the next one comes. `start` in site/words.json says how
the program works that the board started with, so change it or empty it then.
"""

import fractions
import json
import os
import shutil
import sys

sys.path.insert(0, os.path.dirname(__file__))
import check_data  # noqa: E402
from records import Folder  # noqa: E402

F = fractions.Fraction


def write(path, value, indent):
    with open(path, "w") as f:
        json.dump(value, f, indent=indent)
        f.write("\n")


def replay(led, sid):
    """The ledger without that submission, or None if it was the only one."""
    left = [s for s in led["submissions"] if s["id"] != sid]
    if len(left) == len(led["submissions"]):
        raise SystemExit(f"no submission on this board is called {sid}")
    if not left:
        return None
    if check_data.start(led)["id"] == sid:
        led["initialRecord"] = left[0]["bound"]
    record, balances = F(led["initialRecord"]), {}
    for s in left:
        points, after = max(record - F(s["bound"]), F(0)), min(record, F(s["bound"]))
        s.update(points=str(points), recordBefore=str(record), recordAfter=str(after))
        record = after
        if points:
            balances[s["account"]] = balances.get(s["account"], F(0)) + points
    return {**led, "submissions": left, "record": str(record), "issued": str(sum(balances.values(), F(0))),
            "balances": [{"account": a, "points": str(p)} for a, p in balances.items()]}


def main():
    root, problem, sid = sys.argv[1:]
    path, folder = os.path.join(root, "problems", problem, "ledger.json"), os.path.join(root, "submissions", problem)
    led = replay(json.load(open(path)), sid)
    shutil.rmtree(os.path.join(folder, sid) if led else folder)
    if led:
        write(path, led, 1)
        for s in led["submissions"]:
            write(os.path.join(folder, s["id"], "verdict.json"), s, 2)
    else:
        shutil.rmtree(os.path.dirname(path))
        led = {"record": None, "issued": "0", "submissions": []}
    index = os.path.join(root, "index.json")
    entries = json.load(open(index))
    for e in entries:
        if e["id"] == problem:
            e.update(record=led["record"], issued=led["issued"], submissions=len(led["submissions"]))
    write(index, entries, 2)
    site = os.path.join(check_data.ROOT, "site")
    bad = check_data.check(Folder(root), json.load(open(os.path.join(site, "problems.json")))
                           + [c["problem"] for c in json.load(open(os.path.join(site, "closed.json")))])
    sys.exit("\n".join(bad) if bad else 0)


if __name__ == "__main__":
    main()
