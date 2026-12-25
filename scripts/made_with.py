"""Which AI agent and model a submission says it was made with.

    python3 scripts/made_with.py FILE      prints what the board will show

The submitted file may name them in comment lines at its very top, before
anything else, each on its own line and each optional:

    -- agent: Claude Code
    -- model: Claude Opus 5

A Scheme file does the same with `;` in place of `--`. The lines are part of the
file, so the signature on the check result covers them, and the file on the
data branch is their only record. They are the submitter's own word. Nothing
checks them, and they decide nothing: points go to the GitHub account.

The text is untrusted. A name has at most 40 characters, from a set that cannot
make markup, a mention or a web link. A name that does not fit is left out, and
the submission counts all the same.
"""

import re
import sys

LONGEST = 40
LINE = re.compile(r"(?:--+|;+)\s*(agent|model)\s*:(.*)", re.IGNORECASE)
NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9 ._:/+()-]*")
ALLOWED = (f"a name has at most {LONGEST} characters: English letters, digits, spaces "
           "and . _ : / + - ( ), starting with a letter or digit")


def read(source):
    """({"agent": name or None, "model": name or None}, [the fields left out])."""
    names, bad = {"agent": None, "model": None}, []
    seen = set()
    for line in source.decode("utf-8", "replace").removeprefix("\ufeff").splitlines():
        line = line.strip()
        if line and not line.startswith(("--", ";")):
            break
        m = LINE.fullmatch(line)
        if not m or m.group(1).lower() in seen:
            continue
        field, name = m.group(1).lower(), " ".join(m.group(2).split())
        if not name:
            continue
        seen.add(field)
        if len(name) <= LONGEST and NAME.fullmatch(name) and "//" not in name:
            names[field] = name
        else:
            bad.append(field)
    return names, bad


def main():
    with open(sys.argv[1], "rb") as f:
        names, bad = read(f.read())
    for field, name in names.items():
        print(f"{field}: {name or ('left out, because ' + ALLOWED if field in bad else 'not named')}")


if __name__ == "__main__":
    main()
