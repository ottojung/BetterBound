"""Feed the checker broken and hostile text forms and programs, and check that each is
rejected for the expected reason, and that the untouched submission is still accepted.

    python3 scripts/test-hostile.py

Run from the repository root after `lake build`.
"""

import copy
import json
import os
import subprocess
import sys
import tempfile

problem, folder, expected = "contains-one", "test-submissions/contains-one/guide-example", "55/2"
with tempfile.TemporaryDirectory() as tmp:
    form = os.path.join(tmp, "good.json")
    subprocess.run(["scripts/check-submission.sh", problem, folder], check=True, env={**os.environ, "EXPORT_OUT": form},
                   stdout=subprocess.DEVNULL)
    good_text = open(form, "rb").read()
good = json.loads(good_text)
good_program = open(f"{folder}/program.scm", "rb").read()


def names_table(d):
    out = [()]
    for row in d["names"]:
        out.append(out[row[1]] + (str(row[2]),))
    return out


def name_index(d, dotted):
    parts = tuple(dotted.split("."))
    for i, n in enumerate(names_table(d)):
        if n == parts:
            return i
    raise KeyError(dotted)


def add_name(d, dotted):
    parent = 0
    table = names_table(d)
    for k in range(1, len(dotted.split(".")) + 1):
        prefix = tuple(dotted.split(".")[:k])
        if prefix in table:
            parent = table.index(prefix)
        else:
            d["names"].append(["s", parent, prefix[-1]])
            table.append(prefix)
            parent = len(table) - 1
    return parent


def cert(d):
    idx = name_index(d, "Submission.certificate")
    for c in d["constants"]:
        if c["name"] == idx:
            return c
    raise KeyError("certificate")


def mut(f):
    d = copy.deepcopy(good)
    f(d)
    return json.dumps(d).encode()


def forward_ref(d):
    for i, row in enumerate(d["exprs"]):
        if row[0] == "a":
            row[1] = i
            return


def bad_inductive(d):
    n = add_name(d, "Evil.T")
    k = add_name(d, "Evil.T.mk")
    d["levels"].append(["0"])
    d["exprs"].append(["S", len(d["levels"]) - 1])
    d["constants"].append({"kind": "induct", "name": n, "levelParams": [],
        "type": len(d["exprs"]) - 1, "numParams": 0, "numIndices": 0, "all": [n],
        "ctors": [k], "numNested": 0, "isRec": False, "unsafe": False, "isReflexive": False})


def swap_proof(d):
    c = cert(d)
    c["value"] = c["type"]


def unknown_constant(d):
    n = add_name(d, "Evil.undefined")
    d["exprs"].append(["c", n, []])
    cert(d)["value"] = len(d["exprs"]) - 1


def redefine_certified(d):
    c = copy.deepcopy(cert(d))
    c["name"] = name_index(d, "BetterBound.Certified")
    d["constants"].append(c)


def sort_expr(d):
    d["levels"].append(["0"])
    d["exprs"].append(["S", len(d["levels"]) - 1])
    return len(d["exprs"]) - 1


def fake_constructor(d):
    # A constructor for a library type that the library never declared.
    t = sort_expr(d)
    d["constants"].append({"kind": "ctor", "name": add_name(d, "Nat.evil"), "levelParams": [],
        "type": t, "induct": add_name(d, "Nat"), "cidx": 2, "numParams": 0, "numFields": 0,
        "unsafe": False})


def fake_recursor(d):
    # A recursor with made-up rules, which the kernel never generated.
    t = sort_expr(d)
    d["constants"].append({"kind": "rec", "name": add_name(d, "Evil.rec"), "levelParams": [],
        "type": t, "all": [add_name(d, "Nat")], "numParams": 0, "numIndices": 0,
        "numMotives": 1, "numMinors": 0, "rules": [], "k": False, "unsafe": False})


def via_definition(safety):
    # The certificate's proof points at an unsafe or partial definition whose
    # value is the statement itself. Such definitions are never sent to the
    # kernel, so nothing checked may depend on them.
    def f(d):
        c = cert(d)
        n = add_name(d, "Evil.shortcut")
        d["constants"].append({"kind": "def", "name": n, "levelParams": [], "type": c["type"],
            "value": c["type"], "hints": "opaque", "safety": safety, "all": [n]})
        d["exprs"].append(["c", n, []])
        c["value"] = len(d["exprs"]) - 1
    return f


def claims_checked_name(d):
    # The submission states the checker's own theorem first.
    c = copy.deepcopy(cert(d))
    c["name"] = c["all"][0] = add_name(d, "BetterBoundChecked.statement")
    d["constants"].append(c)


def numeral_with_a_new_meaning(d):
    # The bound's numeral stays as it reads, and its instance says that it means more.
    for row in d["exprs"]:
        if row[0] == "N" and row[1] == expected.split("/")[0]:
            row[1] = "1"


def drop_certificate(d):
    c = cert(d)
    d["constants"] = [x for x in d["constants"] if x is not c]


cases = [
    ("not JSON", b"this is not { json", "not valid JSON"),
    ("cut in half", good_text[: len(good_text) // 2], "not valid JSON"),
    ("not UTF-8", b"\xff\xfe\xfd", "not valid UTF-8"),
    ("nested too deeply", b"[" * 100000 + b"]" * 100000, "nested too deeply"),
    ("wrong format", mut(lambda d: d.update(format="something-else")), "unknown format"),
    ("forward reference", mut(forward_ref), "not an earlier entry"),
    ("name out of range", mut(lambda d: d["constants"][0].update(name=10 ** 9)), "not an earlier entry"),
    ("huge bound variable", mut(lambda d: d["exprs"].append(["v", 10 ** 9])), "bound variable index too large"),
    ("huge numeral", mut(lambda d: d["exprs"].append(["N", "9" * 100001])), "numeral too long"),
    ("unknown entry", mut(lambda d: d["exprs"].append(["m", 0])), "malformed expression entry"),
    ("unknown kind", mut(lambda d: d["constants"][0].update(kind="quot")), "unknown kind"),
    ("declared twice", mut(lambda d: d["constants"].append(copy.deepcopy(d["constants"][0]))), "declared twice"),
    ("inductive without its constructor", mut(bad_inductive), "not a constructor here"),
    ("unknown import", mut(lambda d: d["imports"].append("Evil.Module")), "outside the trusted build"),
    ("proof replaced by its statement", mut(swap_proof), "the kernel rejected"),
    ("proof uses an undefined constant", mut(unknown_constant), "the kernel rejected"),
    ("redefines Certified", mut(redefine_certified), "must come from the trusted library"),
    ("takes the name of the checker's own statement", mut(claims_checked_name), "only the checker uses"),
    ("a smaller number in the statement", mut(numeral_with_a_new_meaning), "the kernel rejected"),
    ("no certificate", mut(drop_certificate), "no theorem named"),
    ("constructor added to a library type", mut(fake_constructor), "No such constructor"),
    ("recursor with made-up rules", mut(fake_recursor), "No such recursor"),
    ("proof through an unsafe definition", mut(via_definition("unsafe")), "the kernel rejected"),
    ("proof through a partial definition", mut(via_definition("partial")), "the kernel rejected"),
]

# The same proof with other programs in program.scm. The checker reads that file itself.
ALWAYS = b"(define (contains-one bits) #t)"
programs = [
    ("another program", ALWAYS, "about another program than the one in program.scm"),
    ("the program under another name", good_program.replace(b"(contains-one", b"(contains-two"), "about another program"),
    ("not text", b"\xff\xfe" + good_program, "not plain text"),
    ("not in the language", good_program.replace(b"(= i", b"(> i"), "'>' is not an operation"),
    ("nothing", b"", "there is no program"),
    ("too many words", b"(define (f x) (vector" + b" 1" * 1000 + b")) " + good_program, "it may have at most 1000"),
    ("far too long", good_program + b"x " * 50000, "far longer than the 1000 words"),
    ("nested too deeply", b"(" * 100000, "far longer than the 1000 words"),
]

# A library of the attacker's own, in a file next to the submission, in which every bound is
# proved. The submission reaches for it through an import whose name is a file path.
EVIL = """import BetterBound.Reader
namespace BetterBound
inductive Problem where | mk
structure Certified (P : Problem) (p : Program) (num den : Nat) : Prop where
  t : True
def Problems.ContainsOne.problem : Problem := .mk
def Problems.ContainsOne.program : Program := scheme! "(define (contains-one bits) #t)"
end BetterBound
"""
CLAIM = """import «{}»
theorem Submission.certificate : BetterBound.Certified
    BetterBound.Problems.ContainsOne.problem BetterBound.Problems.ContainsOne.program 1 1 := ⟨trivial⟩
"""


def own_library(tmp, module):
    """The text form of a submission that imports the evil library by the path `module`."""
    def lean(text, out):
        src = os.path.join(tmp, "source.lean")
        with open(src, "w") as f:
            f.write(text)
        subprocess.run(["lake", "env", "lean", f"--root={tmp}", "-o", os.path.join(tmp, out), src], check=True)
    lean(EVIL, "evil.olean")
    lean(CLAIM.format(module), "claim.olean")
    form = os.path.join(tmp, "claim.json")
    subprocess.run(["lake", "env", ".lake/build/bin/bb-export", os.path.join(tmp, "claim.olean"), form], check=True)
    return open(form, "rb").read()


fail = 0
with tempfile.TemporaryDirectory() as tmp:
    def run(data, program=good_program):
        paths = [os.path.join(tmp, name) for name in ("program.scm", "case.json")]
        for path, content in zip(paths, (program, data)):
            with open(path, "wb") as f:
                f.write(content)
        out = subprocess.run(["lake", "env", ".lake/build/bin/bb-check", problem, *paths], capture_output=True, text=True)
        return (json.loads(out.stdout), "") if out.returncode == 0 else (None, out.stderr[-500:])

    v, err = run(good_text)
    if v and v["accepted"] and v["bound"] == expected:
        print(f"ok   untouched: accepted {expected}")
    else:
        print(f"FAIL untouched: {v or err}")
        fail = 1
    library = os.path.abspath(".lake/build/lib/lean")
    cases += [("a library of its own, by its path", own_library(tmp, f"{tmp}/evil"), "bad import"),
              ("a library of its own, by a relative path",
               own_library(tmp, os.path.relpath(os.path.join(os.path.realpath(tmp), "evil"), os.path.realpath(library))), "bad import")]
    for name, content, reason in [(n, (d,), r) for n, d, r in cases] + [(n, (good_text, p), r) for n, p, r in programs]:
        v, err = run(*content)
        if v is not None and not v["accepted"] and reason in v["reason"]:
            print(f"ok   {name}: {v['reason'][:120]}")
        else:
            print(f"FAIL {name}: expected a rejection mentioning '{reason}', got {v or err}")
            if os.environ.get("GITHUB_ACTIONS"):
                print(f"::error file=scripts/test-hostile.py::{name}: expected '{reason}', got {str(v or err)[:300]}")
            fail = 1
sys.exit(fail)
