"""Close a problem's board: it takes nothing new, and its records and points stay.

    python3 scripts/close-problem.py PROBLEM "One sentence that says what was wrong." [--next NEW_PROBLEM]

For a problem that turned out to have a mistake (docs/intent-records/records.md). It moves
the problem's entries from site/problems.json and site/words.json to site/closed.json, with
the date and the commit that defines the problem for the last time, so run it before
changing anything else. Then take the problem out of BetterBound/Problems.lean,
BetterBound/Problems/, site/js/inputs.js, site/programs/ and test-submissions/, run
scripts/problem-facts.lean, and add the repaired one under a new id. The records
on the data branch are left as they are.
"""

import argparse
import datetime
import json
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def path(name):
    return os.path.join(ROOT, "site", name)


def read(name):
    with open(path(name), encoding="utf-8") as f:
        return json.load(f)


def write(name, value):
    with open(path(name), "w", encoding="utf-8") as f:
        json.dump(value, f, indent=1 if name == "problems.json" else 2, ensure_ascii=False)
        f.write("\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("problem")
    ap.add_argument("why")
    ap.add_argument("--next")
    args = ap.parse_args()
    problems, words, closed = read("problems.json"), read("words.json"), read("closed.json")
    entry = next((p for p in problems if p["id"] == args.problem), None)
    if entry is None:
        raise SystemExit(f"there is no open problem called {args.problem}")
    commit = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
    closed.append({"id": args.problem, "closedAt": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
                   "why": args.why, "next": args.next, "commit": commit, "problem": entry, "words": words.pop(args.problem)})
    write("problems.json", [p for p in problems if p is not entry])
    write("words.json", words)
    write("closed.json", closed)


if __name__ == "__main__":
    main()
