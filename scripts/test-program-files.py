#!/usr/bin/env python3
"""Run the website's downloadable program files in an ordinary R5RS Scheme.

    test-program-files.py FILE.scm ...

Each file is what a visitor downloads: a comment naming the problem, the
prelude, and the program. This loads the file unchanged into chibi-scheme's R5RS
mode, calls the program on a range of inputs and checks every answer against
the problem's own definition, written here in Python. It also runs the example
in the file's comment.
"""

import random
import re
import subprocess
import sys
import tempfile


def bits_of_bytes(xs):
    return [(x >> i) & 1 for x in xs for i in range(8)]


def vec(bits):
    return "(vector" + "".join(f" {b}" for b in bits) + ")"


def show(bits):
    return "#(" + " ".join(str(b) for b in bits) + ")"


def cases(problem):
    rng = random.Random(7)
    if problem == "contains-one":
        inputs = [[], [0], [1], [0, 0, 0], [0, 0, 1], [1, 0, 0, 0]]
        inputs += [[rng.randint(0, 1) for _ in range(rng.randint(0, 12))] for _ in range(20)]
        return [(vec(x), "1" if 1 in x else "0") for x in inputs]
    if problem in ("sort-bytes", "sort-bytes-low-memory"):
        inputs = [[], [7], [200, 3, 77], [5, 5, 1], [255, 0, 128, 64]]
        inputs += [[rng.randint(0, 255) for _ in range(rng.randint(0, 6))] for _ in range(10)]
        return [(vec(bits_of_bytes(x)), show(bits_of_bytes(sorted(x)))) for x in inputs]
    if problem == "collatz":
        return [(str(n), "1") for n in range(1, 40)]
    sys.exit(f"no test inputs for problem {problem}")


def main(paths):
    fail = 0
    for path in paths:
        text = open(path, encoding="utf-8").read()
        problem = re.match(r"; Better Bound, ([\w-]+):", text)
        name = re.findall(r"^\(define \(([\w?!-]+) ", text, re.M)
        example = re.search(r"this prints (.*):\n;   (\(write .*\))\n", text)
        if not problem or not name or not example:
            print(f"FAIL {path}: not a program file")
            fail = 1
            continue
        problem, name = problem.group(1), name[-1]
        runs = cases(problem)
        calls = "".join(f"(write ({name} {x}))\n(newline)\n" for x, _ in runs)
        with tempfile.NamedTemporaryFile("w", suffix=".scm", delete=False) as f:
            f.write(text + "\n" + example.group(2) + "\n(newline)\n" + calls)
        out = subprocess.run(["chibi-scheme", "-xscheme.r5rs", f.name],
                             capture_output=True, text=True, timeout=600)
        got = out.stdout.split("\n")
        want = [example.group(1)] + [a for _, a in runs]
        if out.returncode != 0 or got[:len(want)] != want:
            print(f"FAIL {path}: {out.stderr.strip()[:300]}")
            for i, (g, w) in enumerate(zip(got, want)):
                if g != w:
                    print(f"     answer {i}: got {g}, want {w}")
            fail = 1
        else:
            print(f"ok   {path}: {len(want)} answers right ({problem}, {name})")
    return fail


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
