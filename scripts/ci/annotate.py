"""Turn Lean errors in a build log into GitHub annotations, so they show on the
pull request without opening the log."""

import re
import sys

START = re.compile(r"^(error|warning): ([^:\s]+\.lean):(\d+):(\d+): (.*)$")


def main():
    lines = open(sys.argv[1], encoding="utf-8", errors="replace").read().splitlines()
    current = None
    found = []
    for line in lines:
        m = START.match(line)
        if m:
            if current:
                found.append(current)
            current = [m.group(1), m.group(2), m.group(3), m.group(4), [m.group(5)]]
        elif current and (line.startswith("  ") or line == "" or not re.match(r"^[✔✖⚠]|^(trace|info|error|warning):", line)):
            current[4].append(line)
        else:
            if current:
                found.append(current)
            current = None
    if current:
        found.append(current)
    for kind, f, l, c, msg in found:
        if kind != "error":
            continue
        text = "\n".join(msg).strip()[:3000].replace("%", "%25").replace("\r", "").replace("\n", "%0A")
        print(f"::error file={f},line={l},col={int(c) + 1}::{text}")


if __name__ == "__main__":
    main()
