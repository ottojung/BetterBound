"""The library modules that a submission needs, for building only those and not all of
Better Bound, Mathlib and what comes with Mathlib.

    modules.py PROBLEM FILE    the problem's module and what FILE imports, one per line

FILE is a submission as it was sent, or its text form (.json). It comes from a
contributor, so what it imports are only names to look for. A name counts if it is a plain
module name and there is such a file in BetterBound or in a package, so Lake must have
fetched the packages before. The checker finds that a module is missing by itself (Tools/Check.lean).
"""

import glob
import json
import os
import re
import sys

NAME = re.compile(r"[A-Z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")
MOST = 200


def imports(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        if path.endswith(".json"):
            got = json.load(f).get("imports")
            return [n for n in got if isinstance(n, str)] if isinstance(got, list) else []
        if path.endswith(".scm"):
            return []
        return re.findall(r"\bimport\s+(?:all\s+)?(\S+)", f.read())


def modules(problem, names, root="."):
    own = [p["module"] for p in json.load(open(os.path.join(root, "site", "problems.json"))) if p["id"] == problem]
    if not own:
        sys.exit(f"::error::There is no problem called {problem}.")
    out, packages = [], glob.glob(os.path.join(root, ".lake", "packages", "*"))
    for n in own + names:
        where = [root] if n.split(".")[0] == "BetterBound" else packages
        if NAME.fullmatch(n) and n not in out and any(os.path.isfile(os.path.join(w, *n.split(".")) + ".lean") for w in where):
            out.append(n)
    return out[:MOST]


if __name__ == "__main__":
    print("\n".join(modules(sys.argv[1], imports(sys.argv[2]))))
