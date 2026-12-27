"""Static checks on the check workflow that signs results (check.yml) and on the
Submit workflow that calls it. They guard the properties verify.py relies on.

    python3 scripts/test-check-workflow.py
"""

import glob
import json
import os
import re
import sys

import yaml

check = yaml.safe_load(open(".github/workflows/check.yml"))
record = yaml.safe_load(open(".github/workflows/submissions.yml"))
submit = yaml.safe_load(open(".github/workflows/submit.yml"))
jobs = check["jobs"]
fail = 0


def want(ok, what):
    global fail
    print(("ok   " if ok else "FAIL ") + what)
    fail |= not ok


on = check.get(True, check.get("on"))
want(list(on) == ["workflow_call"] and not on["workflow_call"], "it takes no inputs or secrets from the caller")
want(check.get("permissions") == {}, "no permissions unless a job asks")
want(set(jobs) == {"identify", "compile", "check"}, "three jobs: identify, compile, check")
want("id-token" not in jobs["compile"]["permissions"] and "attestations" not in jobs["compile"]["permissions"]
     and jobs["compile"]["permissions"] == {"contents": "read"},
     "the job that runs submission code can only read: it cannot get a signing token")
names = [s.get("name") for s in jobs["check"]["steps"]]
ifs = {s["name"]: s["if"] for s in jobs["check"]["steps"] if "if" in s}
BUILD = "Build the checker and what it needs of the trusted library"
want(jobs["check"]["needs"] == "identify" and "if" not in jobs["check"] and "if" not in jobs["compile"]
     and names.index(BUILD) < names.index("Wait for the compile") < names.index("Fetch the compiled text"),
     "signing runs on its own machine, gets ready during the compile and waits for it")
AGAIN = "steps.sign.outcome == 'failure'"
want(ifs == {"Give the signing service a minute": AGAIN, "Sign the result, second try": AGAIN},
     "every submission goes through the same steps")
want([s["name"] for s in jobs["check"]["steps"] if s.get("continue-on-error")] == ["Sign the result"],
     "no step can fail unnoticed but the first try at signing")
for name, job in jobs.items():
    want(job["runs-on"] == "ubuntu-latest", f"{name} runs on GitHub's machines")
    for step in job["steps"]:
        uses = step.get("uses", "")
        want(not uses.startswith("actions/cache"), f"{name} uses no cache the caller could fill")
        if uses.startswith("actions/checkout"):
            w = step.get("with", {})
            want(w.get("persist-credentials") is False, f"{name}: checkout keeps no token")
            if w.get("repository"):
                own = "steps.id" if name == "check" else "needs.identify"
                want(w["repository"] == "ottojung/BetterBound" and w["ref"] == "${{ %s.outputs.sha }}" % own,
                     f"{name}: Better Bound's code at the signed commit")
sign = [s for s in jobs["check"]["steps"] if s.get("uses", "").startswith("actions/attest")]
want(len(sign) == 2 and sign[0]["with"] == sign[1]["with"] and sign[0]["with"]["subject-path"] == "signed/*",
     "it signs the two files that the signing job copied itself")
last = jobs["check"]["steps"][-2:]
want(last[0] is sign[1] and last[1]["name"] == "Accepted or turned down",
     "a refusal is signed first, and then turns the run red")
run = " ".join(s.get("run", "") for s in jobs["check"]["steps"])
want("needs.compile" not in run and "lean -o" not in run and "lake env lean " not in run, "the signing job never compiles submission code")
# Another job of the same run can be on a machine that the caller owns, so what it
# says is not trusted: the signing job works out the commit and the files by itself.
want("needs.identify" not in str(jobs["check"]["steps"]) and "needs.compile" not in str(jobs["check"]["steps"]),
     "the signing job takes no value from another job")
want([s.get("id") for s in jobs["check"]["steps"]][1] == "id"
     and jobs["check"]["steps"][:2] == jobs["identify"]["steps"],
     "the signing job identifies the submission first, in the same way")
idrun = jobs["identify"]["steps"][-1]["run"]
want("job_workflow_sha" in idrun and "ottojung/BetterBound/.github/workflows/check.yml@" in idrun,
     "the commit comes from GitHub's signed token")
most = json.load(open("config/submissions.json"))["maxBytes"]
want(f"MOST = {most} " in idrun, "the check and the recording take submissions of the same size")
want(submit["jobs"]["check"]["uses"] == "ottojung/BetterBound/.github/workflows/check.yml@main",
     "the Submit workflow calls Better Bound's copy, not the fork's own")

# Nothing that a stranger does starts a workflow that can write or that holds a secret.
MAY_START = {"push", "schedule", "workflow_dispatch", "workflow_call"}
for path in sorted(glob.glob(".github/workflows/*.yml")):
    w = yaml.safe_load(open(path))
    won = w.get(True, w.get("on"))
    name = os.path.basename(path)
    if name == "ci.yml":
        want(set(won) <= MAY_START | {"pull_request"} and all(v == "read" for v in w["permissions"].values())
             and not any("permissions" in j for j in w["jobs"].values()), "ci.yml runs on pull requests and can only read")
        want("submissions/**" in won["pull_request"]["paths-ignore"], "ci.yml does not run for a submission")
    else:
        want(set(won) <= MAY_START, f"{name}: no pull request, comment or other act of a stranger starts it")
    want(all("timeout-minutes" in j or "uses" in j for j in w["jobs"].values()), f"{name}: every job has a time limit")

# Bringing a fork up to date must not start our own workflows there.
for name in ("submissions", "pages", "wake", "ci", "scale"):
    for at, job in yaml.safe_load(open(f".github/workflows/{name}.yml"))["jobs"].items():
        want("needs" in job or "github.repository == 'ottojung/BetterBound'" in str(job.get("if")), f"{name}.yml: {at} does not run in a fork")

# The recording side runs from main, one run at a time, and never checks out a pull request.
want(record.get("permissions") == {}, "recording has no permissions unless a job asks")
want(record["concurrency"] == {"group": "submissions", "cancel-in-progress": False}, "recording runs one at a time")
job, = record["jobs"].values()
for step in job["steps"]:
    if step.get("uses", "").startswith("actions/checkout"):
        w = step.get("with", {})
        want(w.get("ref") == "main" and "repository" not in w and w.get("persist-credentials") is False,
             "recording checks out main as it is now, and keeps no token")
    want("github.event" not in str(step), "recording uses nothing from the event that started it")
want("attestations" in job["permissions"] and "id-token" not in job["permissions"],
     "recording can read signatures but cannot sign")
caches = [(os.path.basename(p), s["with"]["path"]) for p in glob.glob(".github/workflows/*.yml")
          for j in yaml.safe_load(open(p))["jobs"].values() for s in j.get("steps", []) if "cache@" in s.get("uses", "")]
want(sorted(caches) == [("ci.yml", ".lake/build/bin/bb-ledger"), ("ci.yml", ".lake/build/bin/bb-steps"), ("ci.yml", "passed"),
                        ("submissions.yml", "main/.lake/build/bin/bb-ledger")],
     "only three tools and a mark are kept between runs, and nothing where submissions are checked")
# The mark says that the checker's tests passed on the same files, so its name covers all they read.
# Of two long files they read only a few lines, and the step "facts" puts those into the name.
ci = yaml.safe_load(open(".github/workflows/ci.yml"))["jobs"]
key = next(s["with"]["key"] for s in ci["checker"]["steps"] if s.get("id") == "before")
covered = {p for g in re.findall(r"'([^']*)'", key) for p in glob.glob(g, recursive=True)}
reads = {"scripts/" + s for s in re.findall(r"scripts/([\w./-]+)", " ".join(s.get("run", "") for s in ci["checker"]["steps"] if s.get("id") != "facts"))}
reads |= {"scripts/check-submission.sh", "scripts/ci/modules.py", "scripts/try-program.mjs", "scripts/made_with.py", "scripts/scheme.py"}
todo = ["scripts/try-program.mjs"]
while todo:
    at = todo.pop()
    new = {os.path.normpath(os.path.join(os.path.dirname(at), f)) for f in re.findall(r'(?:from|import) "(\.[^"]*)"', open(at).read())} - reads
    reads |= new
    todo += new
want(len(reads) > 12 and reads <= covered, f"the checker's tests run again when a file that they read changes {sorted(reads - covered)}")

# Only what a submission names is built, and only if it is a module of ours or of Mathlib.
sys.path.insert(0, "scripts/ci")
import modules  # noqa: E402
import tempfile  # noqa: E402

with tempfile.TemporaryDirectory() as d:
    def named(name, text):
        with open(os.path.join(d, name), "w") as f:
            f.write(text)
        return modules.modules("contains-one", modules.imports(os.path.join(d, name)))
    ours, tactic = "BetterBound.Problems.ContainsOne", "BetterBound.Certify"
    want(named("a.lean", f"import {ours} import {tactic}\n") == [ours, tactic], "the modules that a file imports are built")
    want(named("a.json", json.dumps({"imports": [tactic, 3, "--help", "../x", "BetterBound.Nothing", "BetterBound.", "Tools.Check", "BetterBoundTests.Costs", "A B"]}))
         == [ours, tactic], "and nothing else that it names")
    want(named("b.json", '{"imports": 1}') == [ours], "the problem's own module always is")

# The submission is one folder with its two files, and nothing else is let through.
PROGRAM = idrun[idrun.index("PYTHON'") + 7:idrun.rindex("PYTHON\n")].replace("\nmain()", "")
look = {"__name__": "identify"}
exec(PROGRAM, look)
P, L, SMALL = "submissions/contains-one/a/program.scm", "submissions/contains-one/a/proof.lean", "x"
for what, files, ok in [
        ("both files", {P: SMALL, L: SMALL}, True), ("no proof", {P: SMALL}, False), ("no program", {L: SMALL}, False), ("nothing", {}, False),
        ("a third file", {P: SMALL, L: SMALL, "submissions/contains-one/a/more.lean": SMALL}, False),
        ("a file for another problem", {P: SMALL, L: SMALL, "submissions/reach/a/proof.lean": SMALL}, False),
        ("files in two folders", {P: SMALL, "submissions/contains-one/b/proof.lean": SMALL}, False),
        ("another file name", {P: SMALL, "submissions/contains-one/a/Proof.lean": SMALL}, False),
        ("a folder too deep", {P.replace("/a/", "/a/b/"): SMALL, L.replace("/a/", "/a/b/"): SMALL}, False),
        ("a bad name", {P.replace("/a/", "/A$/"): SMALL, L.replace("/a/", "/A$/"): SMALL}, False),
        ("a link for a file", {P: SMALL, L: None}, False),
        ("a link to a folder beside them", {P: SMALL, L: SMALL, "submissions/contains-one/b": None}, False)]:
    with tempfile.TemporaryDirectory() as d:
        for path, text in files.items():
            os.makedirs(os.path.dirname(os.path.join(d, path)), exist_ok=True)
            if text is None:
                os.symlink("/etc" if path.endswith("/b") else "/etc/passwd", os.path.join(d, path))
            else:
                with open(os.path.join(d, path), "w") as f:
                    f.write(text)
        try:
            found = look["submission"](d)
        except SystemExit as err:
            found = None
            want(str(err).startswith("::error::"), f"identify says what is wrong with {what}")
        want((found == "submissions/contains-one/a") if ok else found is None, f"identify {'takes' if ok else 'refuses'} {what}")
sys.exit(fail)
