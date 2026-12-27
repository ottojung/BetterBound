#!/usr/bin/env python3
"""Programs and inputs on which every interpreter of the language has to agree.

    python3 scripts/cases.py | lake env .lake/build/bin/bb-steps > RESULTS
    node scripts/site/steps.mjs RESULTS       the website's interpreter
    python3 scripts/test-r5rs.py RESULTS      ordinary R5RS Schemes and scripts/scheme.py

Prints lines of JSON {"program": TEXT, "inputs": TEXT}: every program in test-submissions/ and test-data/ on
its problem's example and on random inputs like it, small random programs, and programs
with a random mistake. The same ones every time, so that a failure can be looked into.
"""

import glob
import json
import os
import random

import scheme

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R = random.Random(20261226)
pick = R.choice


def text(form):
    return f"({' '.join(map(text, form))})" if isinstance(form, list) else form


def like(value):
    """A random input of the same shape. It need not be one that the problem allows."""
    if isinstance(value, list):
        cells = value[1:]
        return ["vector", *(like(pick(cells)) for _ in range(R.randint(0, len(cells) + 2) if cells else 0))]
    if value in ("#t", "#f"):
        return pick(["#t", "#f"])
    number = str(R.randint(-9 if value[0] == "-" else 0, pick([3, 2 * abs(int(value)) + 1])))
    return number if R.random() < 0.9 else ["+", number, "1"]


NUMBERS = ["0", "1", "2", "3", "-1", "7", "-300", str(2 ** 70 + 7)]


def random_program():
    """A few procedures and a call of the last. A value's kind is n for a number, b for #t or
    #f, v for a vector and none for no value. Most programs run to the end."""
    made, names = [], iter(f"x{i}" for i in range(10 ** 6))

    def value(kind, env, depth):
        if R.random() < 0.005:
            kind = pick("nbv")  # a mistake now and then
        known = [x for x, k in env if k == kind]
        if depth <= 0 or R.random() < 0.2:
            if known and R.random() < 0.8:
                return pick(known)
            return {"n": pick(NUMBERS), "b": pick(["#t", "#f"]), "v": f"(vector {pick(NUMBERS)} 5 #t 2)"}[kind]

        def v(k):
            return value(k, env, depth - 1)
        ways = {"n": lambda: pick([f"(+ {v('n')} {v('n')})", f"(- {v('n')} {v('n')})", f"(vector-length {v('v')})",
                                   f"(vector->number (vector {v('b')} {v('b')} #t))", f"(vector-ref {v('v')} {pick('0113')})",
                                   f"(vector->number (number->vector {v('n')}))"]),
                "b": lambda: pick([f"(= {v('n')} {v('n')})", f"(< {v('n')} {v('n')})", f"(vector-ref (number->vector {v('n')}) 0)"]),
                "v": lambda: pick([f"(vector {v('n')} {v('n')})", f"(vector {v('n')} {v('v')} {v('b')})",
                                   f"(make-vector {pick('0234')} {v(pick('nbv'))})", f"(number->vector {v('n')})"])}
        shared = [ways[kind], ways[kind], lambda: f"(if {v(pick('bbn'))} {v(kind)} {v(kind)})", lambda: names_first(kind, env, depth)]
        shared += [lambda f=f: call(f, env, depth) for f in made if f["kind"] == kind and not f["writes"]]
        return pick(shared)()

    def call(f, env, depth):
        return f"({' '.join([f['name'], *(value(k, env, depth - 1) for k in f['takes']), *f['last']])})"

    def write(env, depth):
        row = value("v", env, 0)
        return pick([f"(vector-set! {row} {pick('0013')} {value(pick('nnbv'), env, depth - 1)})",
                     f"(if {value('b', env, depth - 1)} (vector-set! {row} 1 {value('n', env, 1)}))"])

    def names_first(kind, env, depth):
        env, given = list(env), []
        for _ in range(R.randint(1, 3)):
            x, k = next(names), pick("nbv")
            given.append(f"({x} {value(k, env, depth - 1)})")
            env.append((x, k))
        return f"(let* ({' '.join(given)}) {value(kind, env, depth - 1)})"

    def body(kind, env, depth, writes):
        return " ".join([*(write(env, depth) for _ in range(R.randint(1, 2) if writes else 0)), value(kind, env, depth)])

    out, count = [], R.randint(1, 4)
    for i in range(count):
        f = {"name": f"p{i}", "kind": pick("nbv"), "takes": [pick("nbvv") for _ in range(R.randint(0, 3))],
             "writes": R.random() < 0.3, "last": []}
        env = [(next(names), k) for k in f["takes"]]
        head, inside = [f["name"], *(x for x, _ in env)], body(f["kind"], env, 3, f["writes"])
        if i < count - 1 and R.random() < 0.6:  # a loop that counts down
            again = f"({f['name']} {' '.join([*(value(k, env, 1) for k in f['takes']), '(- left 1)'])})"
            head, f["last"] = [*head, "left"], [str(R.randint(0, 5))]
            inside = f"(if (= left 0) {body(f['kind'], env, 2, False)} (begin {write(env, 1) if f['writes'] else 0} {again}))"
        out.append(f"(define ({' '.join(head)}) {inside})")
        made.append(f)
    return "\n".join(out), " ".join(value(k, [], 0) for k in made[-1]["takes"])


def broken(program):
    """The program with one token left out, doubled or replaced by another."""
    tokens = scheme.tokens(program)
    i = pick([i for i, t in enumerate(tokens) if t not in "()" or R.random() < 0.1])
    tokens[i:i + 1] = pick([[], [tokens[i]] * 2, [pick(tokens)], ["set!"], ["7"]])
    return " ".join(tokens)


def cases():
    with open(os.path.join(ROOT, "site", "problems.json"), encoding="utf-8") as f:
        problems = json.load(f)
    samples = {p["id"]: p["sample"] for p in problems}
    for folder in ("test-submissions", "test-data/submissions"):
        for path in sorted(glob.glob(os.path.join(ROOT, folder, "*", "*", "program.scm"))):
            given = samples[path.split(os.sep)[-3]]
            sample = scheme.read(given)
            with open(path, encoding="utf-8") as f:
                program = f.read()
            yield program, given
            for _ in range(20):
                yield program, " ".join(text(like(x)) for x in sample)
            for _ in range(3):
                yield broken(program), given
    for odd in ("; \r(define (f) 2)", "; \u2028", "; \u202e", "; \u00e9", "\r\n; fine\t\r\n"):
        yield f"(define (f) 1) {odd}", ""
    yield "(define (f) (let* () 1))", ""
    for _ in range(1500):
        program, inputs = random_program()
        yield program, inputs
        if R.random() < 0.1:
            yield broken(program), inputs


if __name__ == "__main__":
    for program, inputs in cases():
        print(json.dumps({"program": program, "inputs": inputs}))
