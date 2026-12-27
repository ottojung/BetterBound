"""Build the static website from main's site source and the data branch.

    build.py --data DATA --out OUT_DIR [--data-commit SHA]

DATA is a folder with the records or a git repository where the data branch is checked out
(scripts/ci/records.py).

The site only displays the repository: it copies site/ and puts every problem's
ledger next to it as JSON, so the browser never calls GitHub. A submission's
program, as the file for any R5RS Scheme that the checker wrote, is copied to
data/programs/<problem>/<id>.scm for viewing and download. The agent and the
model that a submission names are read from its program.scm (scripts/made_with.py);
both are null in site.json when it names none. Every problem's reference program
is in site/programs/<problem>.scm. A problem whose board is closed is in
site/closed.json (scripts/close-problem.py) and keeps its ledger.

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
sys.path.append(os.path.join(ROOT, "scripts", "ci"))
import made_with  # noqa: E402
from check_data import start  # noqa: E402
from records import records  # noqa: E402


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
    last = json.loads(next(data.many(["queue.json"]))) if "queue.json" in data.names else {}
    return {"paused": limits["paused"], **{k: limits[k] for k in ("perAccountPerDay", "mostPerAccountPerDay", "othersPerDay")},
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
    data, ledgers = records(args.data), {}
    known = {f"problems/{p['id']}/ledger.json": p for p in problems + [c["problem"] for c in closed]}
    there = [name for name in known if name in data.names]
    found = dict(zip(there, data.many(there)))
    for name, p in known.items():
        ledgers[p["id"]] = json.loads(found[name]) if name in found else {
            "problem": p["id"], "initialRecord": None, "record": None, "issued": "0",
            "balances": [], "submissions": []}
    entries = [(f"submissions/{pid}/{s['id']}/", s) for pid, led in ledgers.items() for s in led["submissions"]]
    programs = data.many([folder + name for folder, _ in entries for name in ("program.scm", "r5rs.scm")])
    first, starts = {f"submissions/{pid}/{start(led)['id']}/": pid for pid, led in ledgers.items() if led["submissions"]}, {}
    for folder, s in entries:
        program, r5rs = next(programs), next(programs)
        if folder in first:
            starts[first[folder]] = agent_text.Start(s["id"], program.decode(), r5rs.decode())
        s.update(made_with.read(program)[0])
        s["signed"] = folder + "signature.json" in data.names
        dst = os.path.join(out_data, "programs", *folder.split("/")[1:3]) + ".scm"
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(dst, "wb") as f:
            f.write(r5rs)
    repository = os.environ.get("GITHUB_REPOSITORY", "ottojung/BetterBound")
    settings = json.load(open(os.path.join(ROOT, "config", "site.json")))
    site = {
        "url": settings["url"],
        "setupGB": agent_text.SETUP_GB,
        "problems": problems,
        "words": words,
        "closed": closed,
        "trial": settings["trial"],
        "ledgers": ledgers,
        "queue": queue(data),
        "dataCommit": args.data_commit,
        "builtAt": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "repository": repository,
    }
    agent_text.write(args.out, site, starts)
    with open(os.path.join(out_data, "site.json"), "w") as f:
        json.dump(site, f, indent=1)
    with open(os.path.join(args.out, ".nojekyll"), "w"):
        pass
    stamp(args.out, site["url"])
    print(f"built {args.out} with {len(problems)} problems, "
          f"{sum(len(l['submissions']) for l in ledgers.values())} submissions")


if __name__ == "__main__":
    main()
