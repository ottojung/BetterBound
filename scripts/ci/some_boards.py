"""Copy a few boards from the data branch into a folder of their own.

    some_boards.py DATA OUT ID ...      these problems' boards
    some_boards.py DATA OUT --newest N --random M

DATA is a repository where the data branch is checked out (records.py), and only what is copied is
fetched. CI looks at a few real boards in this way, and not at all of them: there can be thousands.
The second form takes those that got their first program last, and as many others.
"""

import argparse
import json
import os
import random

from records import records

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("data")
    ap.add_argument("out")
    ap.add_argument("ids", nargs="*")
    ap.add_argument("--newest", type=int, default=0)
    ap.add_argument("--random", type=int, default=0)
    args = ap.parse_args()
    data = records(args.data)
    with open(os.path.join(ROOT, "site", "problems.json"), encoding="utf-8") as f:
        ids = args.ids or [p["id"] for p in json.load(f) if f"problems/{p['id']}/ledger.json" in data.names]
    if not args.ids:  # new problems are at the end of the list
        cut = max(len(ids) - args.newest, 0)
        ids = random.sample(ids[:cut], min(args.random, cut)) + ids[cut:]
    ledgers = [f"problems/{i}/ledger.json" for i in ids]
    wanted = set(ids)
    names = ledgers + sorted(n for n in data.names if n.startswith("submissions/") and n.split("/")[1] in wanted)
    for name, content in zip(names, data.many(names)):
        path = os.path.join(args.out, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(content)
    print(f"copied {len(ids)} boards: {', '.join(ids)}")


if __name__ == "__main__":
    main()
