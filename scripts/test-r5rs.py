#!/usr/bin/env python3
"""Run programs in ordinary R5RS Schemes and compare what they answer with Lean.

    python3 scripts/cases.py | .lake/build/bin/bb-steps > RESULTS
    .lake/build/bin/bb-steps prelude > PRELUDE
    python3 scripts/test-r5rs.py RESULTS.jsonl PRELUDE.scm [FILE.scm ...]
    python3 scripts/test-r5rs.py FILE.scm ...

Each program of RESULTS runs on its inputs in chibi-scheme's R5RS mode and in Guile, after the
two definitions of PRELUDE. It has to give the same answers, and stop with an error where Lean
says "error". scripts/scheme.py, the interpreter that the site links to, has to give the same
answers too. Each FILE is one that the site gives people to download: it runs unchanged, and
the example in its comment has to print what the comment says.
"""

import concurrent.futures
import itertools
import json
import re
import subprocess
import sys
import tempfile

import scheme

SCHEMES = {"chibi-scheme": ["chibi-scheme", "-xscheme.r5rs"], "guile": ["guile", "--no-auto-compile"]}
# An error ends a run of a Scheme, so each needs one of its own, and chibi-scheme takes seconds.
ERRORS = {"chibi-scheme": 20, "guile": 1000}


def run(command, text):
    """What a Scheme prints for a file, line by line, and whether it came to the end."""
    with tempfile.NamedTemporaryFile("w", suffix=".scm") as f:
        f.write(text)
        f.flush()
        out = subprocess.run([*command, f.name], capture_output=True, text=True, timeout=600)
    return out.stdout.splitlines(), out.returncode == 0


def call(r):
    return f"({scheme.read(r['program'])[-1][1][0]} {r['inputs']})"


def check_answers(name, prelude, runs):
    """What is wrong with the runs that end with an answer. They all go in one file, in which
    every program replaces the one before."""
    parts, last = [prelude], None
    for r in runs:
        if r["program"] != last:
            parts.append(last := r["program"])
        parts.append(f"(write {call(r)})(newline)")
    got, _ = run(SCHEMES[name], "\n".join(parts) + "\n")
    for r, g in itertools.zip_longest(runs, got):
        if g != r["answer"]:
            return f"{name} gives {g}, not {r['answer']}, for {call(r)} with\n{r['program']}"
    return None


def check_error(name, prelude, r):
    got, ended = run(SCHEMES[name], f"{prelude}\n{r['program']}\n(write {call(r)})\n")
    return f"{name} gives {got}, not an error, for {call(r)} with\n{r['program']}" if ended else None


def check_scheme_py(r):
    got = scheme.written(scheme.answer(r["program"], call(r)))
    return f"scripts/scheme.py gives {got}, not {r['answer']}, for {call(r)} with\n{r['program']}" if got != r["answer"] else None


def check_file(path):
    with open(path, encoding="utf-8") as f:
        text = f.read()
    example = re.search(r"this prints (.*):\n;   (\(write .*\))\n", text)
    if not example:  # it takes long, so the checker did not write an answer down
        return None
    for name, command in SCHEMES.items():
        if (got := run(command, f"{text}\n{example.group(2)}\n")) != ([example.group(1)], True):
            return f"{path}: {name} prints {got} for the example"
    return None


def main(*files):
    runs, prelude = [], ""
    if files[0].endswith(".jsonl"):
        results, prelude, *files = files
        with open(results, encoding="utf-8") as f:
            runs = [r for r in map(json.loads, f) if "refused" not in r]
        with open(prelude, encoding="utf-8") as f:
            prelude = f.read()
    answers = [r for r in runs if r["answer"] != "error"]
    errors = [r for r in runs if r["answer"] == "error"]
    with concurrent.futures.ThreadPoolExecutor() as pool:
        jobs = [*(pool.submit(check_answers, name, prelude, answers) for name in SCHEMES),
                *(pool.submit(check_error, name, prelude, r) for name, most in ERRORS.items() for r in errors[:most]),
                *(pool.submit(check_file, path) for path in files)]
        bad = [why for why in [*map(check_scheme_py, answers), *(job.result() for job in jobs)] if why]
    for why in bad[:20]:
        print(f"FAIL {why}")
    print(f"{len(answers)} answers, {len(errors)} errors and {len(files)} files compared, {len(bad)} differ")
    return bool(bad or not (answers or files))


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
