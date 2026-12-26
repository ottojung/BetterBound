"""Build the static website from main's site source and the data branch.

    build.py --data DATA_DIR --out OUT_DIR [--data-commit SHA]

The site only displays the repository: it copies site/ and puts every problem's
ledger next to it as JSON, so the browser never calls GitHub. A submission's
program.scm, which the checker wrote from the program it certified, is copied to
data/programs/<problem>/<id>.scm for viewing and download. The agent and the
model that a submission names are read from its own file (scripts/made_with.py);
both are null in site.json when it names none. Every problem's
reference program is in site/programs/<problem>.scm. A problem whose board is closed
is in site/closed.json (scripts/close-problem.py) and keeps its ledger.

For AI agents it writes the same facts as plain text: agents.txt, and
agents/<problem>.txt for each problem.
"""

import argparse
import datetime
import glob
import hashlib
import json
import os
import re
import shutil
import sys

import agent_text

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.append(os.path.join(ROOT, "scripts"))
import made_with  # noqa: E402


def stamp(out, url):
    """Give every script, style and data address in the built site the same
    ?v=<hash of the whole site>, so a browser never mixes files from two builds, and fill in the site's own address."""
    digest = hashlib.sha256()
    paths = sorted(os.path.join(d, f) for d, _, fs in os.walk(out) for f in fs)
    for path in paths:
        with open(path, "rb") as f:
            digest.update(os.path.relpath(path, out).encode() + b"\0" + f.read())
    version = digest.hexdigest()[:12]
    for path in paths:
        if path.endswith((".js", ".html")):
            with open(path, encoding="utf-8") as f:
                text = f.read()
            text = re.sub(r'((?:from |URL\()"\./[\w-]+\.js|(?:src|href)="(?:js/[\w-]+\.js|style\.css)|"data/site\.json)"',
                          rf'\1?v={version}"', text)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text.replace("{{url}}", url))


def queue(data):
    """The waiting submissions, from the last sweep, with the limits as main has them now."""
    limits = json.load(open(os.path.join(ROOT, "config", "submissions.json")))
    path = os.path.join(data, "queue.json")
    last = json.load(open(path)) if os.path.exists(path) else {}
    return {"paused": limits["paused"], "perAccountPerDay": limits["perAccountPerDay"],
            "waitDays": limits["waitDays"], "count": last.get("count", 0), "waiting": last.get("waiting", []), "changedAt": last.get("changedAt")}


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
    closed = json.load(open(os.path.join(ROOT, "site", "closed.json")))
    ledgers = {}
    for p in problems + [c["problem"] for c in closed]:
        path = os.path.join(args.data, "problems", p["id"], "ledger.json")
        if os.path.exists(path):
            ledgers[p["id"]] = json.load(open(path))
        else:
            ledgers[p["id"]] = {
                "problem": p["id"], "initialRecord": p["initialRecord"],
                "record": p["initialRecord"], "issued": "0",
                "balances": [], "submissions": []}
    for pid, led in ledgers.items():
        for s in led["submissions"]:
            folder = os.path.join(args.data, "submissions", pid, s["id"])
            # a file with a proof, or a program alone that the checker wrote the proof for
            s["file"] = next(n for n in ("Submission.lean", "Submission.scm")
                             if os.path.exists(os.path.join(folder, n)))
            with open(os.path.join(folder, s["file"]), "rb") as f:
                s.update(made_with.read(f.read())[0])
            s["signed"] = os.path.exists(os.path.join(folder, "signature.json"))
            src = os.path.join(folder, "program.scm")
            dst = os.path.join(out_data, "programs", pid, s["id"] + ".scm")
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            shutil.copyfile(src, dst)
    repository = os.environ.get("GITHUB_REPOSITORY", "ottojung/BetterBound")
    owner, name = repository.split("/")
    site = {
        "url": f"https://{owner.lower()}.github.io/{name}/",
        "setupGB": agent_text.SETUP_GB,
        "problems": problems,
        "words": words,
        "closed": closed,
        "trial": json.load(open(os.path.join(ROOT, "config", "site.json")))["trial"],
        "ledgers": ledgers,
        "queue": queue(args.data),
        "dataCommit": args.data_commit,
        "builtAt": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "repository": repository,
    }
    agent_text.write(args.out, site)
    with open(os.path.join(out_data, "site.json"), "w") as f:
        json.dump(site, f, indent=1)
    with open(os.path.join(args.out, ".nojekyll"), "w"):
        pass
    stamp(args.out, site["url"])
    print(f"built {args.out} with {len(problems)} problems, "
          f"{sum(len(l['submissions']) for l in ledgers.values())} submissions")


if __name__ == "__main__":
    main()
