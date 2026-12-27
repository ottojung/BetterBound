"""Play scripts/submit.sh against a stand-in for GitHub's command line, gh.

    python3 scripts/test-submit.py

The stand-in keeps a fork whose Actions are off until they are turned on, as GitHub's are.
Like gh, it prints GitHub's refusals where the answers go. It needs jq and bash.
"""

import base64
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UP, FORK = "ottojung/BetterBound", "robin/BetterBound"
GH = '''#!/usr/bin/env python3
import json, os, re, subprocess, sys
at = os.environ["PLAY"]
d = json.load(open(at))
a = sys.argv[1:]
if a[0] == "--version":
    sys.exit(0)
method, jq, fields, path, i = None, None, {}, None, 1
while i < len(a):
    if a[i] in ("-X", "--jq", "-f", "-F", "--input"):
        v = a[i + 1]
        if a[i] == "-X": method = v
        elif a[i] == "--jq": jq = v
        elif a[i] == "--input": fields = json.load(sys.stdin)
        else: fields[v.split("=", 1)[0]] = v.split("=", 1)[1]
        i += 2
    else:
        path, i = a[i], i + 1
method = method or ("POST" if fields else "GET")
path, _, query = path.partition("?")
d["calls"].append([method, path])
UP, FORK = "ottojung/BetterBound", "robin/BetterBound"


def done(answer, code=0):
    json.dump(d, open(at, "w"))
    if code:
        print(json.dumps(answer))
        sys.exit("gh: " + answer["message"])
    out = json.dumps(answer)
    if jq:
        out = subprocess.run(["jq", "-r", jq], input=out, text=True, capture_output=True, check=True).stdout.rstrip()
    print(out)
    sys.exit(0)


no = {"message": "Not Found", "status": "404"}
if path == "user": done({"login": "robin"})
if path == f"repos/{UP}/forks": d["fork"] = True; done({"full_name": FORK})
if path.startswith(f"repos/{FORK}"):
    if not d["fork"]: done(no, 1)
    p = path[len(f"repos/{FORK}"):]
    if p == "": done({"full_name": FORK, "parent": {"full_name": UP}})
    if p == "/compare/ottojung:main...main": done({"merge_base_commit": {"sha": "ba5e"}})
    if p == "/actions/permissions": d["on"] = d["on"] or not d["stuck"]; done({})
    if p == "/actions/workflows/submit.yml": done({"state": "active"}) if d["on"] else done(no, 1)
    if p == "/actions/workflows/submit.yml/runs":
        d["looks"] += 1
        if d["lost"]: done({"workflow_runs": []})
        r = {"status": "in_progress", "conclusion": None, "id": 7, "html_url": "https://run/7"}
        if d["looks"] > 1: r.update(status="completed", conclusion="failure" if d["red"] else "success")
        done({"workflow_runs": [r]})
    if p == "/actions/workflows/submit.yml/dispatches": d["lost"], d["looks"] = fields["ref"] not in d["branch"], 0; done({})
    if p == "/actions/runs/7/jobs": done({"jobs": [{"id": 8, "conclusion": "failure"}]})
    if p == "/check-runs/8/annotations": done([{"annotation_level": "failure", "message": m} for m in (d["red"], "Process completed with exit code 1.")])
    if p == "/git/blobs": d["files"].append(fields["content"]); done({"sha": "b10b%d" % len(d["files"])})
    if p == "/git/trees": d["tree"] = fields; done({"sha": "7ree"})
    if p == "/git/commits": d["commit"] = fields; done({"sha": "c0c0"})
    if p == "/git/refs": d["branch"] = fields["ref"]; done({})
    if p.startswith("/git/ref/heads/"): done({"object": {"sha": "c0c0"}}) if d["branch"] == "refs/heads/" + p[15:] else done(no, 1)
    done(no, 1)
if path == f"repos/{UP}/pulls" and method == "POST":
    d["prs"].append({"number": 5 + len(d["prs"]), "state": "open", "said": [], "new": True, **fields}); done(d["prs"][-1])
if path == f"repos/{UP}/pulls":
    done([p for p in reversed(d["prs"]) if f"state={p['state']}" in query and f"head={p['head']}" in query])
m = re.fullmatch(f"repos/{UP}/(pulls|issues)/([0-9]+)(/comments)?", path)
if m:
    p = next(p for p in d["prs"] if p["number"] == int(m[2]))
    if d["looks"] > 1 and not d["lost"] and p["state"] == "open" and d["answers"]:
        p["state"] = "closed"
    elif p["state"] == "closed" and p.get("new") and d["answers"] and m[3]:
        p["said"].append(d["answers"].pop(0))
    done([{"user": {"login": "github-actions[bot]"}, "body": b} for b in p["said"]] if m[3] else p)
done(no, 1)
'''
fail = 0


def check(what, ok, out=""):
    global fail
    print(("ok   " if ok else "FAIL ") + what + ("" if ok else "\n" + out))
    fail |= not ok


with tempfile.TemporaryDirectory() as tmp:
    os.makedirs(f"{tmp}/bin")
    os.makedirs(f"{tmp}/mine")
    for name, text in [("gh", GH), ("sleep", "#!/bin/sh\n"),
                       ("curl", "#!/bin/sh\necho 'The record is held by submission mine. The record is held by submission other.6.'\n")]:
        with open(f"{tmp}/bin/{name}", "w") as f:
            f.write(text)
        os.chmod(f"{tmp}/bin/{name}", 0o755)
    env = {**os.environ, "BB_DATA": f"{ROOT}/test-data", "PATH": f"{tmp}/bin:{os.environ['PATH']}", "PLAY": f"{tmp}/play.json"}
    folder = f"{tmp}/mine"
    with open(f"{ROOT}/test-data/submissions/count-ones/starting-program/program.scm", "rb") as f:
        program = f.read()
    with open(f"{folder}/program.scm", "wb") as f:
        f.write(program)

    def branch(proof):
        out = subprocess.run(["git", "hash-object", "--stdin"], input=program + proof, capture_output=True)
        return "count-ones-mine-" + out.stdout.decode()[:8]

    # What is written for a folder without a proof.
    proof = subprocess.run(["node", f"{ROOT}/scripts/try-program.mjs", "--proof", "count-ones", f"{folder}/program.scm"],
                           env=env, check=True, capture_output=True).stdout
    check("the written proof has the average", b"CountOnes.problem program 41009 256" in proof, proof.decode())
    BRANCH = branch(proof)

    def play(*args, **start):
        if start or not os.path.exists(env["PLAY"]):
            json.dump({"fork": False, "on": False, "stuck": False, "looks": 0, "lost": False, "red": "", "branch": "", "files": [], "prs": [],
                       "answers": [], "calls": [], **start}, open(env["PLAY"], "w"))
        r = subprocess.run([f"{ROOT}/scripts/submit.sh", *args], env=env, capture_output=True, text=True, timeout=60)
        return r.returncode, r.stdout + r.stderr, json.load(open(env["PLAY"]))

    GOOD = "Accepted. The certified bound is **56**, so @robin earns **1** point on `count-ones`."
    code, out, d = play("count-ones", folder, answers=[GOOD])
    check("it goes from no fork to accepted", code == 0 and GOOD in out and "It is on the website" in out and d["on"], out)
    check("it says whose account it uses, and that the files become public under the license",
          "as @robin" in out and "public" in out and "AGPL-3.0-only" in out, out)
    check("with exactly its two files, at the right place, on top of our main",
          [(t["path"], t["mode"], t["sha"]) for t in d["tree"]["tree"]]
          == [("submissions/count-ones/mine/program.scm", "100644", "b10b1"), ("submissions/count-ones/mine/proof.lean", "100644", "b10b2")]
          and d["tree"]["base_tree"] == "ba5e" and d["commit"]["parents"] == ["ba5e"]
          and [base64.b64decode(f) for f in d["files"]] == [program, proof], str(d))
    check("the proof that it had written is not left behind", os.listdir(folder) == ["program.scm"])
    check("in one pull request to main", [(p["head"], p["base"]) for p in d["prs"]] == [(f"robin:{BRANCH}", "main")])
    code, out, d = play("count-ones", folder)
    check("again: the same result, and nothing is done twice", code == 0 and GOOD in out and len(d["prs"]) == 1, out)
    code, out, d = play("count-ones", folder, "other", answers=[
        "This submission is accepted. It waits.", GOOD.replace("bound", "stored as `other.6`, bound")], fork=True, on=True)
    check("a word in between is not the last word", "not accepted" not in out and "It waits." in out, out)
    code, out, d = play("count-ones", folder, red="Turned down: a sorry", fork=True)
    check("a red check: it says why and stops", code == 1 and "a sorry" in out and "Process completed" not in out, out)
    code, out, d = play("count-ones", folder, red="unknown tactic", fork=True)
    check("a check without a verdict: it says what can be done", code == 1 and "unknown tactic" in out and "gh run rerun 7" in out, out)
    old = {"number": 5, "state": "closed", "head": f"robin:{BRANCH}", "said": ["No result in 3 days.\n\nThis pull request is closed."]}
    code, out, d = play("count-ones", folder, answers=[GOOD], fork=True, on=True, branch=f"refs/heads/{BRANCH}", prs=[old])
    check("a pull request that was closed without a verdict is not used again", code == 0 and len(d["prs"]) == 2, out)
    code, out, d = play("count-ones", folder, answers=[GOOD], fork=True, on=True, lost=True)
    check("a check that does not start by itself is started", code == 0 and GOOD in out, out)
    code, out, d = play("count-ones", folder, stuck=True)
    check("Actions that cannot be turned on: it says what to press, and nothing is public",
          code == 1 and "green button" in out and not d["branch"] and not d["prs"], out)
    with open(f"{folder}/proof.lean", "w") as f:
        f.write("my own proof")
    code, out, d = play("count-ones", folder, answers=[GOOD], fork=True, on=True)
    check("a proof that is there is sent as it is", code == 0 and base64.b64decode(d["files"][1]) == b"my own proof", out)
    with open(f"{folder}/program.scm", "w") as f:
        f.write("(define (count-ones row) (vector-length row))")
    code, out, d = play("count-ones", folder, fork=True)
    check("a wrong program is not sent", code == 1 and "Nothing was sent" in out and all(m == "GET" for m, _ in d["calls"]), out)
sys.exit(fail)
