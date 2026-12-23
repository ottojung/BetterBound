"""Build the static website from main's site source and the data branch.

    build.py --data DATA_DIR --out OUT_DIR [--data-commit SHA]

The site only displays the repository: it copies site/ and puts every problem's
ledger next to it as JSON, so the browser never calls GitHub.
"""

import argparse
import datetime
import json
import os
import shutil

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--data-commit", default="")
    args = ap.parse_args()

    if os.path.exists(args.out):
        shutil.rmtree(args.out)
    shutil.copytree(os.path.join(ROOT, "site"), args.out)
    out_data = os.path.join(args.out, "data")
    os.makedirs(out_data, exist_ok=True)

    problems = json.load(open(os.path.join(ROOT, "site", "problems.json")))
    words = json.load(open(os.path.join(ROOT, "site", "words.json")))
    ledgers = {}
    for p in problems:
        path = os.path.join(args.data, "problems", p["id"], "ledger.json")
        if os.path.exists(path):
            ledgers[p["id"]] = json.load(open(path))
        else:
            ledgers[p["id"]] = {
                "problem": p["id"], "initialRecord": p["initialRecord"],
                "record": p["initialRecord"], "issued": "0",
                "balances": [], "submissions": []}
    site = {
        "problems": problems,
        "words": words,
        "ledgers": ledgers,
        "dataCommit": args.data_commit,
        "builtAt": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "repository": os.environ.get("GITHUB_REPOSITORY", "ottojung/BetterBound"),
    }
    with open(os.path.join(out_data, "site.json"), "w") as f:
        json.dump(site, f, indent=1)
    with open(os.path.join(args.out, ".nojekyll"), "w"):
        pass
    print(f"built {args.out} with {len(problems)} problems, "
          f"{sum(len(l['submissions']) for l in ledgers.values())} submissions")


if __name__ == "__main__":
    main()
