"""Turn Lean errors in a build log into GitHub annotations, so they show on the
pull request without opening the log. GitHub shows at most 10 error annotations
per step, so all errors of one file go into one annotation."""

import re
import sys

START = re.compile(r"^(error|warning): ([^:\s]+\.lean):(\d+):(\d+): (.*)$")
OTHER = re.compile(r"^([✔✖⚠] |trace: |info: |error: |warning: )")


def main():
    lines = open(sys.argv[1], encoding="utf-8", errors="replace").read().splitlines()
    by_file = {}
    current = None
    for line in lines:
        m = START.match(line)
        if m:
            current = None
            if m.group(1) == "error":
                current = [f"line {m.group(3)}: {m.group(5)}"]
                by_file.setdefault(m.group(2), []).append(current)
        elif current is not None and not OTHER.match(line):
            current.append(line)
        else:
            current = None
            if line.startswith("error:") and not START.match(line):
                by_file.setdefault("lakefile.toml", []).append([line])
    for f, errs in list(by_file.items())[:10]:
        text = "\n\n".join("\n".join(e[:25]) for e in errs)[:6000]
        text = text.replace("%", "%25").replace("\r", "").replace("\n", "%0A")
        print(f"::error file={f}::{text}")


if __name__ == "__main__":
    main()
