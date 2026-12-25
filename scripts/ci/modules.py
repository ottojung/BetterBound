"""The library modules that a submission needs, for building only those and not all of
Better Bound and Mathlib.

    modules.py PROBLEM FILE    the problem's module and what FILE imports, one per line

FILE is a submission as it was sent, or its text form (.json). It comes from a
contributor, so its imports are only names to look for: a name counts if it is a plain
module name of BetterBound or Mathlib and there is such a file, and it leaves out anything
else. The checker finds that a module is missing by itself (Tools/Check.lean).
"""

import json
import os
import re
import sys

NAME = re.compile(r"(?:BetterBound|Mathlib)(?:\.[A-Za-z][A-Za-z0-9_]*)*")
MOST = 200


def imports(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        if path.endswith(".json"):
            got = json.load(f).get("imports")
            return [n for n in got if isinstance(n, str)] if isinstance(got, list) else []
        if path.endswith(".scm"):
            return []
        return re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", f.read(), re.M)


def modules(problem, names, root="."):
    own = [p["module"] for p in json.load(open(os.path.join(root, "site", "problems.json"))) if p["id"] == problem]
    out = []
    for n in own + names:
        where = root if n.startswith("BetterBound") else os.path.join(root, ".lake", "packages", "mathlib")
        # Mathlib's own files are only there once Lake has fetched them.
        there = os.path.isfile(os.path.join(where, *n.split(".")) + ".lean") or not os.path.isdir(where)
        if NAME.fullmatch(n) and there and n not in out:
            out.append(n)
    return out[:MOST]


if __name__ == "__main__":
    print("\n".join(modules(sys.argv[1], imports(sys.argv[2]))))
