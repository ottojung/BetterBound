#!/usr/bin/env python3
"""Run the website's downloadable program files in an ordinary R5RS Scheme.

    test-program-files.py ANSWERS.json FILE.scm ...

Each file is what a visitor downloads: a comment naming the problem, the
prelude, and the program. This loads the file unchanged into chibi-scheme's R5RS
mode, calls the program on inputs of its problem and compares every answer with that
of the problem's proved reference program on our own machine, from ANSWERS.json
(scripts/site/steps.mjs). It also runs the example in the file's comment.
scripts/scheme.py, the interpreter that the site links to, has to give the same answers
on the first few.
"""

import json
import os
import re
import subprocess
import sys
import tempfile

import scheme

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def written(value):
    return "#(" + " ".join(map(str, value)) + ")" if isinstance(value, list) else str(value)


def check(path, answers, problems):
    """What is wrong with a file, or nothing."""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    problem = re.match(r"; Better Bound, ([\w-]+):", text)
    name = re.findall(r"^\(define \(([\w?!-]+) ", text, re.M)
    example = re.search(r"this prints (.*):\n;   (\(write .*\))\n", text)
    if not problem or not name or not example:
        return "not a program file"
    runs = answers[problem.group(1)]
    if not problems[problem.group(1)]["oneAnswer"] and os.path.relpath(path, ROOT).split(os.sep)[0] != "site":
        runs = []  # its answers can be right and still differ from the reference program's
    calls = [f"({name[-1]} {x})" for x, _ in runs]
    with tempfile.NamedTemporaryFile("w", suffix=".scm") as f:
        f.write("\n(newline)\n".join([text + "\n" + example.group(2), *(f"(write {c})" for c in calls), ""]))
        f.flush()
        out = subprocess.run(["chibi-scheme", "-xscheme.r5rs", f.name], capture_output=True, text=True, timeout=600)
    got, want = out.stdout.split("\n"), [example.group(1)] + [a for _, a in runs]
    if out.returncode != 0:
        return out.stderr.strip()[:300]
    for call, g, w in zip(["the example", *calls], got + [""] * len(want), want):
        if g != w:
            return f"{call} gives {g}, not {w}"
    for call, w in list(zip(calls, want[1:]))[:5]:
        if written(scheme.answer(text, call)) != w:
            return f"scripts/scheme.py gives another answer to {call}"
    print(f"ok   {path}: {len(want)} answers")
    return None


def main(answers, *paths):
    with open(answers, encoding="utf-8") as f:
        answers = json.load(f)
    with open(os.path.join(ROOT, "site", "problems.json"), encoding="utf-8") as f:
        problems = {p["id"]: p for p in json.load(f)}
    bad = {path: why for path in paths if (why := check(path, answers, problems))}
    for path, why in bad.items():
        print(f"FAIL {path}: {why}")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
