"""Build the static website from main's site source and the data branch.

    build.py --data DATA --out OUT_DIR [--data-commit SHA]

DATA is a folder with the records or a git repository where the data branch is checked out
(scripts/ci/records.py).

The site only displays the repository: it copies site/ and puts the records next to it as JSON,
so the browser never calls GitHub. pages.mjs then writes each page. A page loads only what it shows,
however many problems and submissions there are:

    data/site.json                    what every page needs, and the front page's lists
    data/problems.json                one line for each problem, for the list of problems
    data/boards/<problem>.json        everything about one problem, with its ledger
    data/submissions/<problem>/N.json the programs and verdicts of a hundred submissions: the first
                                      hundred that were recorded in 0.json, and so on
    data/programs/<problem>.scm       the program that holds the record, as the checker wrote it
                                      for any R5RS Scheme
    data/start/<problem>.scm          the program that the board started with, in the same way

The agent and the model that a submission names are read from its program.scm
(scripts/made_with.py); both are null when it names none. A problem that
nobody has solved yet has neither a program nor a record. A problem whose board is closed is in site/closed.json
(scripts/close-problem.py) and keeps its ledger.

For AI agents it writes the same facts as plain text: agents.txt, and
agents/<problem>.txt for each problem (agent_text.py).
"""

import argparse
import datetime
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import urllib.parse

import agent_text

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.append(os.path.join(ROOT, "scripts"))
sys.path.append(os.path.join(ROOT, "scripts", "ci"))
import made_with  # noqa: E402
from check_data import start  # noqa: E402
from records import records  # noqa: E402


# How many submissions share a file of programs and verdicts, and what the boards say of each.
TOGETHER = 100
SAID = ("id", "account", "bound", "points", "recordBefore", "recordAfter", "recordedAt", "agent", "model")


def stamp(out, root):
    """Give every script and data address in the built site the same
    ?v=<hash of the whole site>, so a browser never mixes files from two builds, and fill in the folder that the site is in."""
    digest = hashlib.sha256()
    paths = sorted(os.path.join(d, f) for d, _, fs in os.walk(out) for f in fs)
    for path in paths:
        with open(path, "rb") as f:
            digest.update(os.path.relpath(path, out).encode() + b"\0" + f.read())
    version = digest.hexdigest()[:12]
    for path in paths:
        if path.endswith((".js", "data/site.json")):
            with open(path, encoding="utf-8") as f:
                text = f.read()
            text = re.sub(r'((?:from "(?:\./|\.\./js/)|URL\("\./)[\w-]+\.js)"',
                          rf'\1?v={version}"', text)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text.replace("{{root}}", root).replace("{{version}}", version))


def write(value, *path):
    os.makedirs(os.path.dirname(os.path.join(*path)), exist_ok=True)
    with open(os.path.join(*path), "w", encoding="utf-8") as f:
        json.dump(value, f, ensure_ascii=False, separators=(",", ":"))


def line(p, words, ledger):
    """What the list of problems says of one."""
    king = agent_text.holder(ledger)
    return {**{k: p[k] for k in ("id", "title", "inputsRun")},
            **{k: words[k] for k in ("plain", "topic", "win", "featured", "first")},
            "rules": [r["name"] for r in words["rules"]], "start": ledger["initialRecord"], "record": ledger["record"],
            "submissions": len(ledger["submissions"]), "king": king and {k: king[k] for k in ("account", "recordedAt")}}


# The problems that the front page lists: ones that a programmer knows by name. The two in
# KINDS (site/js/views.js) are shown in a section of their own there, so they are not here.
KNOWN = ["three-sat", "prime", "multiply", "greatest-common-divisor", "edit-distance", "find-word"]


def front(lines, ledgers):
    """What the front page shows: counts, topics, a few problems and the newest records."""
    topics = {}
    for e in lines:
        topics[e["topic"]] = topics.get(e["topic"], 0) + 1
    # When one of these has closed, another problem takes its place.
    rest = [e for e in lines if e["id"] not in KNOWN and not e["featured"]]
    rows = (sorted((e for e in lines if e["id"] in KNOWN), key=lambda e: KNOWN.index(e["id"])) + rest)[:len(KNOWN)]
    cuts = [(s["recordedAt"], e, s) for e in lines for s in ledgers[e["id"]]["submissions"] if s["points"] != "0"]
    newest = sorted(cuts, key=lambda c: c[0], reverse=True)[:5]
    return {"problems": len(lines), "open": sum(e["king"] is None and e["record"] is not None for e in lines), "easy": sum(e["inputsRun"] > 0 for e in lines),
            "topics": sorted(topics.items(), key=lambda t: (-t[1], t[0].lower())), "rows": rows,
            "newest": [{"problem": {"id": e["id"], "title": e["title"]}, **{k: s[k] for k in SAID}} for _, e, s in newest]}


def queue(data, titles):
    """The waiting submissions, from the last sweep, with the limits as main has them now."""
    limits = json.load(open(os.path.join(ROOT, "config", "submissions.json")))
    last = json.loads(next(data.many(["queue.json"]))) if "queue.json" in data.names else {}
    return {"paused": limits["paused"], **{k: limits[k] for k in ("perAccountPerDay", "mostPerAccountPerDay", "othersPerDay")},
            "waitDays": limits["waitDays"], "count": last.get("count", 0), "waiting": [{**w, "title": titles.get(w["problem"])} for w in last.get("waiting", [])], "changedAt": last.get("changedAt")}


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
        s["program"] = r5rs.decode()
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
        "queue": queue(data, {p["id"]: p["title"] for p in problems}),
        "dataCommit": args.data_commit,
        "builtAt": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "repository": repository,
    }
    agent_text.write(args.out, site, starts)
    lines = [line(p, words[p["id"]], ledgers[p["id"]]) for p in problems]
    lines.sort(key=lambda e: not e["featured"])  # the front page's examples come first
    write(lines, out_data, "problems.json")
    titles = {p["id"]: p["title"] for p in problems + [c["problem"] for c in closed]}
    for p in problems + [c["problem"] for c in closed]:
        pid, led = p["id"], ledgers[p["id"]]
        shut = next((c for c in closed if c["id"] == pid), None)
        write({"problem": p, "words": shut["words"] if shut else words[pid],
               "closed": shut and {**{k: shut[k] for k in ("closedAt", "why", "next", "commit")}, "nextTitle": titles.get(shut["next"])},
               "ledger": {**{k: led[k] for k in ("initialRecord", "record", "issued", "balances")},
                          "submissions": [{k: s[k] for k in SAID} for s in led["submissions"]]}}, out_data, "boards", pid + ".json")
        for i in range(0, len(led["submissions"]), TOGETHER):
            write([{k: s[k] for k in ("id", "pr", "checkedBy", "signed", "verdict", "program")} for s in led["submissions"][i:i + TOGETHER]],
                  out_data, "submissions", pid, f"{i // TOGETHER}.json")
        for folder, s in ("programs", agent_text.holder(led)), ("start", start(led)):
            if s:
                os.makedirs(os.path.join(out_data, folder), exist_ok=True)
                with open(os.path.join(out_data, folder, pid + ".scm"), "w", encoding="utf-8") as f:
                    f.write(s["program"])
    write({**{k: site[k] for k in ("url", "setupGB", "trial", "queue", "dataCommit", "builtAt", "repository")}, "version": "{{version}}",
           "closed": [{"id": c["id"], "title": c["problem"]["title"], "closedAt": c["closedAt"], "record": ledgers[c["id"]]["record"]} for c in closed],
           "front": front(lines, ledgers)}, out_data, "site.json")
    with open(os.path.join(args.out, ".nojekyll"), "w"):
        pass
    stamp(args.out, urllib.parse.urlsplit(site["url"]).path)
    subprocess.run(["node", os.path.join(ROOT, "scripts", "site", "pages.mjs"), args.out], check=True)
    print(f"built {args.out} with {len(problems)} problems, "
          f"{sum(len(l['submissions']) for l in ledgers.values())} submissions")


if __name__ == "__main__":
    main()
