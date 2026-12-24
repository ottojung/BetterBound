"""Exercise the recording, holding, releasing and queue code of the workflows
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
github.raw_file = lambda *a, **k: b"-- a submission\n"
github.config = lambda repo: settings
import record  # noqa: E402
import release  # noqa: E402
import submission_pr  # noqa: E402
import submission_queue as bbqueue  # noqa: E402

fail = 0


def check(what, ok):
    global fail
    print(("ok   " if ok else "FAIL ") + what)
    fail |= not ok


def submit(problem, sid, author, num):
    v = {"accepted": True, "reason": "accepted", "problem": problem, "num": num, "den": 1,
         "r5rs": "(define (main) 0)\n", "checkers": ["Lean", "con-ron"]}
    os.environ.update({"PR": "1", "PROBLEM": problem, "ID": sid, "AUTHOR": author,
                       "VERDICT_B64": base64.b64encode(json.dumps(v).encode()).decode(),
                       "HEAD_REPO": f"{author}/repo", "PATH_IN_PR": "x", "HEAD_SHA": "abc",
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

# A problem that holds results keeps them aside, without touching the ledger.
holds = [p["id"] for p in databranch.problems() if p.get("holdForReview")]
check("collatz holds results for review", holds == ["collatz"])
submit("collatz", "b", "bob", 50)
check("the held result is not on the board", on_data("problems", "collatz", "ledger.json") is None)
check("the held result is kept", on_data("held", "collatz", "b", "held.json")["account"] == "bob")
index = {e["id"]: e for e in on_data("index.json")}
check("the index counts the held result", index["collatz"].get("held") == 1)

# Releasing it puts it on the board.
os.environ.update({"PROBLEM": "collatz", "ID": "b", "DECISION": "release", "ACTOR": "owner"})
release.main()
led = on_data("problems", "collatz", "ledger.json")
check("the released result is on the board", led and led["record"] == "50"
      and led["balances"] == [{"account": "bob", "points": "18"}])
check("nothing is held any more", on_data("held", "collatz", "b", "held.json") is None)
check("the submitter heard about it", any(m == "POST" and p.endswith("/issues/1/comments")
      and "released it" in b["body"] for m, p, b in calls))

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
