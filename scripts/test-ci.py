"""Exercise the recording and queue code of the workflows
against a local stand-in for the data branch and for GitHub's API.

    python3 scripts/test-ci.py

Run from the repository root after `lake build bb-ledger`.
"""

import base64
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.dirname(os.path.dirname(__file__)))
tmp = tempfile.mkdtemp()
remote = os.path.join(tmp, "remote.git")
subprocess.run(["git", "init", "-q", "--bare", remote], check=True)
os.environ.update({"REPO": "owner/repo", "GITHUB_TOKEN": "x", "DATA_REMOTE": remote,
                   "MAIN_DIR": ROOT, "DATA_DIR": os.path.join(tmp, "data")})
os.chdir(tmp)
sys.path.insert(0, os.path.join(ROOT, "scripts", "ci"))
import databranch  # noqa: E402
import github  # noqa: E402

calls = []
settings = {"paused": False, "perAccountPerDay": 2, "checksPerSweep": 10}
earlier = []   # pull requests the search finds, as (created_at, author)
labelled = []  # issues the queue lists


def fake_call(method, path, body=None, token=None):
    calls.append((method, path, body))
    if path.startswith("/search/issues"):
        return {"items": [{"created_at": c} for c, _ in earlier]}
    if path.startswith("/repos/owner/repo/issues?"):
        return labelled
    if path.endswith("/comments") and method == "GET" or "/comments?" in path:
        return [{"id": 5, "user": {"login": "github-actions[bot]"},
                 "body": "waiting\n\n<!-- bb-queue run=77 -->"}]
    if path == "/repos/owner/repo/pulls/9":
        return {"number": 9, "user": {"login": "carol"}, "created_at": "2026-12-24T10:00:00Z"}
    if path.startswith("/repos/owner/repo/pulls/9/files"):
        return [{"filename": "submissions/contains-one/c/Submission.lean"}]
    if path == "/repos/owner/repo/actions/runs/77":
        return {"status": "completed"}
    return None


github.call = fake_call
submitted = b"import X\n"  # the file in the pull request
github.raw_file = lambda *a, **k: submitted
github.config = lambda repo: settings
import record  # noqa: E402
import submission_pr  # noqa: E402
import submission_queue as bbqueue  # noqa: E402

fail = 0


def check(what, ok):
    global fail
    print(("ok   " if ok else "FAIL ") + what)
    fail |= not ok


def submit(problem, sid, author, num, name="Submission.lean"):
    v = {"accepted": True, "reason": "accepted", "problem": problem, "num": num, "den": 1,
         "r5rs": "(define (main) 0)\n", "checkers": ["Lean", "con-ron"]}
    os.environ.update({"PR": "1", "PROBLEM": problem, "ID": sid, "AUTHOR": author,
                       "VERDICT_B64": base64.b64encode(json.dumps(v).encode()).decode(),
                       "HEAD_REPO": f"{author}/repo", "PATH_IN_PR": f"submissions/{problem}/{sid}/{name}", "HEAD_SHA": "abc",
                       "CHECKED_BY": "def", "LEAN_VERSION": "Lean 4", "MATHLIB_REV": "m",
                       "EXPORT_SHA256": "00", "EXPORT_RUN": "https://github.com/x"})
    record.main()


def on_data(*parts):
    databranch.fetch()
    p = databranch.path(*parts)
    return json.load(open(p)) if os.path.exists(p) else None


# An ordinary problem goes straight on the board.
submit("contains-one", "a", "alice", 10)
led = on_data("problems", "contains-one", "ledger.json")
check("a result on contains-one is recorded", led and led["record"] == "10")

# Every problem is recorded the same way and at once.
submit("sort-bytes", "b", "bob", 50)
led = on_data("problems", "sort-bytes", "ledger.json")
check("a result on sort-bytes is recorded at once", led and led["record"] == "50"
      and led["balances"] == [{"account": "bob", "points": "310154964"}])
check("the submitter heard about it", any(m == "POST" and p.endswith("/issues/1/comments")
      and "Accepted" in b["body"] for m, p, b in calls))

# The agent and the model that a file names, and names that are left out.
sys.path.append(os.path.join(ROOT, "scripts"))
import made_with  # noqa: E402

none = {"agent": None, "model": None}
for what, source, names, bad in [
    ("both names", b"-- agent: Claude Code\n-- model:  Claude  Opus 5 \nimport X\n", {"agent": "Claude Code", "model": "Claude Opus 5"}, []),
    ("only a model, in Scheme", b"\n;; Model: qwen3:32b\n(define (f x) x)\n", {"agent": None, "model": "qwen3:32b"}, []),
    ("no names", b"-- a submission\nimport X\n", none, []),
    ("an empty line", b"-- agent:\nimport X\n", none, []),
    ("a line below the top", b"import X\n-- agent: Claude Code\n", none, []),
    ("the first of two", b"-- agent: One\n-- agent: Two\n", {"agent": "One", "model": None}, []),
    ("an empty line before a filled one", b"-- agent:\n-- agent: One\n", {"agent": "One", "model": None}, []),
    ("markup", b"-- agent: <b>x</b>\n-- model: Fine 1.0\n", {"agent": None, "model": "Fine 1.0"}, ["agent"]),
    ("the guide's own placeholder", b"-- agent: <your AI agent, such as Claude Code>\n", none, ["agent"]),
    ("a mention", b"-- model: @someone\n", none, ["model"]),
    ("a link", b"-- agent: https://example.org\n", none, ["agent"]),
    ("40 characters", b"-- agent: " + b"x" * 40, {"agent": "x" * 40, "model": None}, []),
    ("41 characters", b"-- agent: " + b"x" * 41, none, ["agent"]),
    ("letters that only look like English", "-- agent: Сlaude".encode(), none, ["agent"]),
    ("text turned around", "-- agent: a\u202eb".encode(), none, ["agent"]),
    ("bytes that are not text", b"-- agent: \xff\xfe\n", none, ["agent"]),
]:
    check(f"names in the file: {what}", made_with.read(source) == (names, bad))

calls.clear()
submitted = b"-- agent: Claude Code\n-- model: `x`\nimport X\n"
submit("contains-one", "named", "carol", 9)
said = next(b["body"] for m, p, b in calls if m == "POST" and p.endswith("/issues/1/comments"))
check("the comment names the agent and says which name is left out",
      "the agent `Claude Code`." in said and "leaves out the file's model line" in said and "`x`" not in said)
check("the ledger is the same with or without names",
      set(on_data("problems", "contains-one", "ledger.json")["submissions"][-1])
      == set(led["submissions"][-1]))
out = os.path.join(tmp, "site")
subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "site", "build.py"), "--data", databranch.DATA_DIR,
                "--out", out], check=True)
shown = json.load(open(os.path.join(out, "data", "site.json")))["ledgers"]["contains-one"]["submissions"]
check("the website gets both fields for every submission",
      [(s["agent"], s["model"]) for s in shown] == [(None, None), ("Claude Code", None)])

# A program without a proof is kept as the file that was sent.
submitted = b"; agent: Claude Code\n(define (main x) 0)\n"
submit("count-ones", "alone", "dave", 40, "Submission.scm")
check("a program without a proof is recorded",
      on_data("problems", "count-ones", "ledger.json")["record"] == "40")
subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "site", "build.py"), "--data", databranch.DATA_DIR,
                "--out", out], check=True)
shown = json.load(open(os.path.join(out, "data", "site.json")))["ledgers"]
check("the website says which kind of file each submission is",
      [s["file"] for s in shown["count-ones"]["submissions"]] == ["Submission.scm"]
      and shown["contains-one"]["submissions"][0]["file"] == "Submission.lean"
      and shown["count-ones"]["submissions"][0]["agent"] == "Claude Code")

# What a turned down submission is told.
import comment  # noqa: E402

for what, verdict, has, lacks in [
    ("a wrong program", {"reason": "On the input 3, ~~~", "budget": 0, "heartbeats": 0, "axioms": []}, "On the input 3, ~ ~ ~", "Axioms"),
    ("a proof with an axiom", {"reason": "an axiom", "budget": 9, "heartbeats": 5, "axioms": ["sorryAx"]}, "Axioms used: sorryAx", "none"),
]:
    calls.clear()
    os.environ["VERDICT_B64"] = base64.b64encode(json.dumps(verdict).encode()).decode()
    sys.argv[1:] = ["--verdict"]
    comment.main()
    check(f"the comment on {what}", has in calls[0][2]["body"] and lacks not in calls[0][2]["body"])

# The daily limit and the pause.
pr = {"user": {"login": "carol"}, "created_at": "2026-12-24T10:00:00Z"}
earlier[:] = [("2026-12-24T09:00:00Z", "carol")]
check("under the limit, checked now", submission_pr.queue_reason("owner/repo", pr) is None)
earlier[:] = [("2026-12-24T08:00:00Z", "carol"), ("2026-12-24T09:00:00Z", "carol")]
check("over the limit, waits", "waits in the queue" in (submission_pr.queue_reason("owner/repo", pr) or ""))
check("the owner has no limit",
      submission_pr.queue_reason("owner/repo", {**pr, "user": {"login": "owner"}}) is None)
settings["paused"] = True
check("paused, waits", "paused" in (submission_pr.queue_reason("owner/repo", pr) or ""))

# The sweep tries a waiting submission again once it may go, and writes the queue.
labelled[:] = [{"number": 9, "pull_request": {}}]
calls.clear()
bbqueue.sweep()
check("paused: nothing is tried again", not any(p.endswith("/rerun") for _, p, _ in calls))
q = on_data("queue.json")
check("the queue file says it is paused", q["paused"] and q["waiting"][0]["waitingFor"] == "pause")
settings["paused"] = False
earlier[:] = []
calls.clear()
bbqueue.sweep()
check("resumed: the waiting run is tried again",
      any(m == "POST" and p == "/repos/owner/repo/actions/runs/77/rerun" for m, p, _ in calls))
q = on_data("queue.json")
check("the queue file lists it as being checked",
      not q["paused"] and q["waiting"][0]["waitingFor"] == "the checker"
      and q["waiting"][0]["problem"] == "contains-one")
sys.exit(fail)
