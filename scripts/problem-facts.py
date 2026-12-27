#!/usr/bin/env python3
"""Write what the tools and the site know about the problems to site/problems.json.

    python3 scripts/problem-facts.py NAME ...            the problems BetterBound/Problems/NAME.lean
    python3 scripts/problem-facts.py --check COMMIT      only compare, for those that changed since then
    python3 scripts/problem-facts.py --changed COMMIT    say which those are

All of it is read off the problems' own files by scripts/problem-facts.lean, so no fact is written
twice. A new problem goes to the end of the list, which is its place on the site.

CI runs the second form. It looks at the problems whose files or entries changed, and at those
that build on them. When a file changed that all problems share, it also takes ten others, and not
all: there can be thousands.
"""

import json
import os
import random
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILE = os.path.join(ROOT, "site", "problems.json")
FOLDER = "BetterBound/Problems/"
SOME = 10


def read(text):
    return {p["module"].split(".")[-1]: p for p in json.loads(text)}


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], check=True, capture_output=True, text=True).stdout


def names():
    """Every problem's name, and the problems whose files it imports."""
    out = {}
    for path in git("ls-files", "--cached", "--others", "--exclude-standard", FOLDER).split():
        if os.path.exists(os.path.join(ROOT, path)):
            name = path[len(FOLDER):].removesuffix(".lean").split("/")[0]
            with open(os.path.join(ROOT, path), encoding="utf-8") as f:
                out.setdefault(name, set()).update(re.findall(r"^import BetterBound\.Problems\.(\w+)", f.read(), re.M))
    return out


def changed(since, entries, uses):
    """The problems to look at after the changes since a commit."""
    paths = git("diff", "--name-only", since, "--", "BetterBound", "lean-toolchain", "lake-manifest.json", "scripts/problem-facts.lean").split()
    before = read(git("show", f"{since}:site/problems.json"))
    found = {p[len(FOLDER):].removesuffix(".lean").split("/")[0] for p in paths if p.startswith(FOLDER)}
    found |= {n for n in entries.keys() | before.keys() if entries.get(n) != before.get(n)}
    while more := {n for n, used in uses.items() if used & found} - found:
        found |= more
    if any(not p.startswith((FOLDER, "BetterBound/Machines", "BetterBound/Prices")) for p in paths):
        found |= set(random.Random(since).sample(sorted(uses), min(SOME, len(uses))))
    return sorted(found & uses.keys())


def look(chosen):
    """The facts about some problems, as text. What belongs to the problems is built on the way."""
    if not chosen:
        return {}
    modules = [m for n in chosen for m in (f"BetterBound.Problems.{n}", f"BetterBound.Problems.{n}.EveryInput")
               if os.path.exists(os.path.join(ROOT, m.replace(".", "/") + ".lean"))]
    subprocess.run(["lake", "build", "Tools.Runner", *modules], cwd=ROOT, check=True, stdout=sys.stderr)
    out = subprocess.run(["lake", "env", "lean", "--run", "scripts/problem-facts.lean", *chosen], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout
    return dict(zip(chosen, out.strip("\n").split("\n\n")))


def written(p):
    return "{" + ",\n  ".join(f"{json.dumps(k)}: {json.dumps(v, ensure_ascii=False, separators=(',', ':'))}" for k, v in p.items()) + "}"


def save(entries):
    """Write the file again, with these entries."""
    with open(FILE, "w", encoding="utf-8") as f:
        f.write("[\n " + ",\n ".join(map(written, entries)) + "\n]\n")


def main():
    args = sys.argv[1:]
    with open(FILE, encoding="utf-8") as f:
        entries, uses = read(f.read()), names()
    if args[:1] == ["--changed"]:
        print(" ".join(changed(args[1], entries, uses)))
        return
    check = args[:1] == ["--check"]
    chosen = changed(args[1], entries, uses) if check else args or sorted(uses)
    if lost := entries.keys() ^ (uses.keys() if check else entries.keys() & uses.keys()):
        if check:
            sys.exit(f"::error file=site/problems.json::it does not have exactly the problems of {FOLDER}: {', '.join(sorted(lost))}")
        entries = {n: p for n, p in entries.items() if n in uses}
    found = {n: json.loads(text) for n, text in look(chosen).items()}
    if check:
        wrong = [n for n in chosen if found[n] != entries[n]]
        if wrong:
            sys.exit(f"::error file=site/problems.json::out of date; run python3 scripts/problem-facts.py {' '.join(wrong)}")
        print(f"current for {', '.join(chosen) or 'every problem: none changed'}")
        return
    entries.update(found)
    ids = [p["id"] for p in entries.values()]
    if len(set(ids)) < len(ids):
        sys.exit("two problems have the same id")
    save(entries.values())
    print(f"wrote the facts about {len(found)} problems")


if __name__ == "__main__":
    main()
