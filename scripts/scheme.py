"""An interpreter for the language of Better Bound, all of it.

    python3 scripts/scheme.py multiply.scm "(multiply 12 (+ 9 9))"

The file is one that the site gives you to download, or one of your own. The second
part calls its program. What this leaves out is counting the steps, which the page of
each problem does, and saying what is wrong with a program that breaks the rules.
"""
import operator, re, sys

OPERATIONS = {
    "+": operator.add, "-": operator.sub, "=": operator.eq, "<": operator.lt,
    "vector": lambda *cells: list(cells), "vector-length": len,
    "vector-ref": operator.getitem, "vector-set!": operator.setitem,
    "make-vector": lambda size, cell: [cell] * size,
    "vector->number": lambda bits: sum(bit << i for i, bit in enumerate(bits)),
    "number->vector": lambda n: [n >> i & 1 == 1 for i in range(n.bit_length())],
}


def tokens(text):
    return re.findall(r"[()]|[^\s()]+", re.sub(";.*", "", text))


def read(text):
    rest = iter(tokens(f"({text})"))

    def form(token):
        return list(map(form, iter(lambda: next(rest), ")"))) if token == "(" else token
    return form(next(rest))


def run(form, names, program):
    while isinstance(form, list):
        word, *rest = form
        if word == "if":
            test, *branches = rest
            form = [*branches, "#f"][run(test, names, program) is False]
        elif word == "let*":
            names = dict(names)
            for name, value in rest[0]:
                names[name] = run(value, names, program)
            form = ["begin", *rest[1:]]
        elif word == "begin":
            for step in rest[:-1]:
                run(step, names, program)
            form = rest[-1]
        else:
            values = [run(part, names, program) for part in rest]
            if word in OPERATIONS:
                return OPERATIONS[word](*values)
            parameters, body = program[word]
            names, form = dict(zip(parameters, values)), ["begin", *body]
    return {"#t": True, "#f": False, **names}[form] if form in names or form[0] == "#" else int(form)


def answer(text, call):
    program = {head[0]: (head[1:], body) for _, head, *body in read(text)}
    return run(read(call)[0], {}, program)


def written(value):
    if isinstance(value, list):
        return "#(" + " ".join(map(written, value)) + ")"
    return {True: "#t", False: "#f"}[value] if isinstance(value, bool) else str(value)


if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf-8") as f:
        print(written(answer(f.read(), sys.argv[2])))
