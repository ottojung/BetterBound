#!/usr/bin/env python3
"""Write what the tools and the site know about the problems to site/problems.json.

    python3 scripts/problem-facts.py NAME ...            the problems BetterBound/Problems/NAME.lean
    python3 scripts/problem-facts.py --check COMMIT      only compare, for those that changed since then
    python3 scripts/problem-facts.py --changed COMMIT    say which those are

All of it is read off the problems' own files by scripts/problem-facts.lean, so no fact is written
twice. A new problem goes to the end of the list, which is its place on the site.

CI runs the second form. It looks at the problems whose files or entries changed, and at those
that build on them. Of the problems that build on another file that changed, such as a shared lemma,
it takes ten, and not all: there can be thousands.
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
# What else decides whether a problem compiles and what is written about it.
TOOLS = ["lean-toolchain", "lake-manifest.json", "lakefile.toml", "Tools/Runner.lean", "scripts/problem-facts.lean", "scripts/problem-facts.py"]
SOME = 10


def read(text):
    return {p["module"].split(".")[-1]: p for p in json.loads(text)}


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], check=True, capture_output=True, text=True).stdout


def names():
    """Every problem's name, and the files in BetterBound/ that it is made of or builds on."""
    imports, out = {}, {}
    for path in git("ls-files", "--cached", "--others", "--exclude-standard", "BetterBound").split():
        if os.path.exists(os.path.join(ROOT, path)):
            with open(os.path.join(ROOT, path), encoding="utf-8") as f:
                imports[path] = [m.replace(".", "/") + ".lean" for m in re.findall(r"^import (BetterBound\.[\w.]+)", f.read(), re.M)]
            if path.startswith(FOLDER):
                out.setdefault(problem_of(path), set()).add(path)
    for files in out.values():
        new = list(files)
        while new:
            new = [p for p in {q for path in new for q in imports.get(path, [])} if p not in files]
            files.update(new)
    return out


def problem_of(path):
    return path[len(FOLDER):].removesuffix(".lean").split("/")[0]


def changed(since, entries, uses):
    """The problems to look at after the changes since a commit."""
    # A file that moved counts at both places.
    paths = set(git("diff", "--name-only", "--no-renames", since, "--", "BetterBound", *TOOLS).split())
    before, own = read(git("show", f"{since}:site/problems.json")), {p for p in paths if p.startswith(FOLDER)}
    found = {n for n in uses if uses[n] & own or entries.get(n) != before.get(n)}
    others = sorted(n for n in uses.keys() - found if uses[n] & paths or not paths.isdisjoint(TOOLS))
    return sorted(found | set(random.Random(since).sample(others, min(SOME, len(others)))))


def look(chosen):
    """The facts about some problems, as text. What belongs to the problems is built on the way."""
    if not chosen:
        return {}
    modules = [m for n in chosen for m in (f"BetterBound.Problems.{n}", f"BetterBound.Problems.{n}.EveryInput")
               if os.path.exists(os.path.join(ROOT, m.replace(".", "/") + ".lean"))]
    subprocess.run(["lake", "build", "BetterBound.Certify", "Tools.Runner", *modules], cwd=ROOT, check=True, stdout=sys.stderr)
    out = subprocess.run(["lake", "env", "lean", "--run", "scripts/problem-facts.lean", *chosen], cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if out.returncode:  # it says there what is wrong with itself
        sys.exit(out.stdout or "the facts could not be read")
    return dict(zip(chosen, out.stdout.strip("\n").split("\n\n")))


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
