"""An interpreter for the language of Better Bound, all of it.

    python3 scripts/scheme.py multiply.scm "(multiply (vector 0 1 1 1 0 1))"

The file is one that the site gives you to download, or one of your own. The second
part calls its program. What this leaves out is counting the steps, which the page of
each problem does, and saying what is wrong with a program that breaks the rules.
"""
import operator, re, sys

OPERATIONS = {
    "+": operator.add, "-": operator.sub, "=": operator.eq, "not": operator.not_,
    "vector": lambda *bits: list(bits), "vector-length": len,
    "vector-ref": operator.getitem, "vector-set!": operator.setitem,
    "make-vector": lambda size, zero: [zero] * size,
    "vector->number": lambda bits: sum(bit << i for i, bit in enumerate(bits)),
    "number->vector": lambda n: [n >> i & 1 for i in range(n.bit_length())],
}


def read(tokens):
    token = next(tokens)
    if token != "(":
        return int(token) if token.isdigit() else token
    return list(iter(lambda: read(tokens), ")"))


def run(form, names):
    while isinstance(form, list):
        word, *rest = form
        if word == "if":
            test, *branches = rest
            form = (branches if run(test, names) else branches[1:] or [None])[0]
        elif word == "begin":
            for step in rest[:-1]:
                run(step, names)
            form = rest[-1]
        elif word == "define" and isinstance(rest[0], list):
            names[rest[0][0]] = rest
            return None
        elif word in ("define", "set!"):
            names[rest[0]] = run(rest[1], names)
            return None
        else:
            values = [run(part, names) for part in rest]
            if word in OPERATIONS:
                return OPERATIONS[word](*values)
            (_, *parameters), *body = names[word]
            names.update(zip(parameters, values))
            form = ["begin", *body]
    return names[form] if isinstance(form, str) else form


def answer(text, call):
    tokens = iter(re.findall(r"[()]|[^\s()]+", f"(begin {re.sub(';.*', '', text)} {call})"))
    return run(read(tokens), {})


if __name__ == "__main__":
    print(answer(open(sys.argv[1]).read(), sys.argv[2]))
