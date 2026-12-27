"""Exercise the code of the Submissions workflow (scripts/ci/submissions.py)
against a local stand-in for the data branch and for GitHub's API.

    python3 scripts/test-ci.py

Run from the repository root after `lake build bb-ledger`. LEDGER_TOOL can name its program file.
"""

import datetime
import fractions
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time as real_time
import urllib.error
import urllib.parse

ROOT = os.path.abspath(os.path.dirname(os.path.dirname(__file__)))
tmp = tempfile.mkdtemp()
remote = os.path.join(tmp, "remote.git")
subprocess.run(["git", "init", "-q", "--bare", remote], check=True)
# Like GitHub, it can leave out the contents of files and hand them over one by one.
for setting in ("uploadpack.allowFilter", "uploadpack.allowAnySHA1InWant"):
    subprocess.run(["git", "-C", remote, "config", setting, "true"], check=True)
os.environ.update({"REPO": "owner/repo", "GITHUB_TOKEN": "x", "DATA_REMOTE": "file://" + remote,
                   "MAIN_DIR": ROOT, "DATA_DIR": os.path.join(tmp, "data")})
os.chdir(tmp)
sys.path.insert(0, os.path.join(ROOT, "scripts", "ci"))
import databranch  # noqa: E402
import github  # noqa: E402

calls = []
settings = {"paused": False, "perAccountPerDay": 3, "mostPerAccountPerDay": 1000, "othersPerDay": 4, "openPerAccount": 3,
            "looksPerSweep": 10, "waitDays": 3, "maxBytes": 1000}
pulls, files, results = {}, {}, {}  # what GitHub has: pull requests, their files, their signed results
fork_runs = {}  # the runs in a fork for a commit; without an entry one is running since it was pushed
clock_age = 1  # days since the clocks were renewed
told_before = {}  # what the bot said in each pull request
site_builds = []  # the builds of the website
broken = {}  # {"errors": …} when GitHub answers only in part
left, rest = 1000, 0  # requests to GitHub left in this hour, and how many seconds are left of it
ACCOUNTS = {"alice": 1, "bob": 2, "carol": 3, "dave": 4, "owner": 5}
START = 162932420  # the starting record of sort-bytes
R5RS = "; For example, this prints 0:\n;   (write (main))\n(define (main) 0)\n"  # like the checker writes it


def run_at(stamp):
    """Runs have numbers that count up. Here they are the time in seconds."""
    return int(datetime.datetime.fromisoformat(stamp.replace("Z", "+00:00")).timestamp())


def pull(number, who, path, program=b"(define (f x) x)\n", num=None, den=1, accepted=True, signed="2026-12-25T10:00:00Z",
         opened=None, pushed=None, **changes):
    """Open a pull request that adds the two files of a submission in the folder `path`, with a
    signed result if num is given. Its check was started when it was pushed, by default just
    before it was signed."""
    uid = ACCOUNTS.setdefault(who, 100 + len(ACCOUNTS))
    stamp = opened or datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    pulls[number] = {
        "number": number, "createdAt": stamp, "baseRefName": "main", "headRefOid": f"{number:040x}",
        "changedFiles": 2, "author": {"login": who, "databaseId": uid},
        "headRepository": {"databaseId": uid * 10, "nameWithOwner": f"{who}/fork"},
        "files": {"nodes": [{"path": f"{path}/{name}", "changeType": "ADDED"} for name in submissions.NAMES]}, "labels": {"nodes": []}, **changes}
    files[f"{number:040x}"] = {"program.scm": program, "proof.lean": b"import X\n"} if isinstance(program, bytes) else program
    if num is not None:
        _, problem, sid = path.split("/")
        v = {"accepted": accepted, "reason": "accepted" if accepted else "a sorry ~~~ @everyone", "problem": problem,
             "bound": str(fractions.Fraction(num, den)), "r5rs": R5RS, "checkers": ["Lean", "con-ron"],
             "budget": 9, "heartbeats": 5, "axioms": [] if accepted else ["sorryAx"]}
        digests = verify.digests(files[f"{number:040x}"])
        results[f"{number:040x}"] = [{"attestation": {"bundle": {"signed": number}}, "verificationResult": {
            "signature": {"certificate": {
                "buildSignerURI": verify.SIGNER_URI, "buildSignerDigest": "1" * 40, "runnerEnvironment": "github-hosted",
                "sourceRepositoryURI": f"https://github.com/{who}/fork", "sourceRepositoryIdentifier": str(uid * 10),
                "sourceRepositoryOwnerIdentifier": str(uid), "sourceRepositoryDigest": f"{number:040x}"}},
            "verifiedTimestamps": [{"timestamp": signed}],
            "statement": {"predicateType": verify.TYPE, "subject": [{"name": n, "digest": {"sha256": d}} for n, d in digests.items()], "predicate": {
                "problem": problem, "id": sid, "files": digests, "checkerCommit": "1" * 40,
                "lean": "Lean 4", "mathlib": "m", "exportSha256": "00", "run": f"https://github.com/{who}/fork/actions/runs/{run_at(pushed or signed)}", "verdict": v}}}}]


def a_run(status, created, updated=None, conclusion=None):
    return {"status": status, "conclusion": conclusion, "created_at": created, "updated_at": updated or created,
            "run_attempt": 1, "html_url": "https://github.com/someone/fork/actions/runs/1"}


def minutes_ago(n):
    return (datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(minutes=n)).strftime("%Y-%m-%dT%H:%M:%SZ")


def fake_call(method, path, body=None, token=None, **patience):
    calls.append((method, path, body))
    if path == "/graphql":
        ask = body["variables"]
        if "ids" in ask:
            assert len(ask["ids"]) <= 100
            rows = [pulls[int(i)] for i in ask["ids"]]
            if any(p.get("monstrous") for p in rows):
                return {"data": None, "errors": [{"message": "timeout"}]}
            return {"data": {"nodes": [{"id": str(p["number"]), "files": p["files"], "commits": {"nodes": [
                {"commit": {"committedDate": p.get("committed", p["createdAt"])}}]}} for p in rows]}}
        rows = [pulls[n] for n in sorted(pulls, reverse=ask["from"] == "DESC")
                if not ask["labels"] or any(x["name"] in ask["labels"] for x in pulls[n]["labels"]["nodes"])]
        at = int(ask["after"] or 0)
        to = at + ask["size"]
        rows, more = rows[at:to], to < len(rows)
        if broken:
            rows = [{**p, "headRepository": None, "author": None, "labels": None} for p in rows]
        return {**broken, "data": {"repository": {"pullRequests": {"pageInfo": {"hasNextPage": more, "endCursor": str(to)}, "nodes": [
            {k: v for k, v in p.items() if k != "files"} | {"id": str(p["number"])} for p in rows]}}}}
    if path == "/rate_limit":
        return {"resources": {"core": {"remaining": left, "reset": real_time.time() + rest}}}
    if method == "PATCH" and body == {"state": "closed"}:
        del pulls[int(path.rsplit("/", 1)[1])]
        told_before.pop(int(path.rsplit("/", 1)[1]), None)
    if path.endswith("/comments?per_page=100"):
        return [{"user": {"login": "github-actions[bot]"}, "body": b} for b in told_before.get(int(path.split("/")[-2]), [])]
    if method == "POST" and path.endswith("/comments"):
        told_before.setdefault(int(path.split("/")[-2]), []).append(body["body"])
    if "/submit.yml/runs?head_sha=" in path:
        sha = path.split("head_sha=")[1].split("&")[0]
        p = next(p for p in pulls.values() if p["headRefOid"] == sha)
        return {"workflow_runs": fork_runs.get(sha, [a_run("in_progress", p.get("committed", p["createdAt"]))])}
    if path.startswith("/repos/owner/repo/pulls?state=all"):
        return [{"number": max(pulls)}] if pulls else []
    if "/pages.yml/runs?" in path:
        return {"workflow_runs": site_builds}
    if path.endswith("/pages.yml/dispatches"):
        site_builds.append({"created_at": "2099-01-01T00:00:00Z", "conclusion": None})
    if method == "DELETE" and "/labels/" in path:
        nodes = pulls[int(path.split("/")[-3])]["labels"]["nodes"]
        nodes[:] = [x for x in nodes if x["name"] != urllib.parse.unquote(path.split("/")[-1])]
    if "/actions/runs/" in path:
        return {"created_at": datetime.datetime.fromtimestamp(int(path.rsplit("/", 1)[1]), datetime.timezone.utc)
                .strftime("%Y-%m-%dT%H:%M:%SZ")}
    if path in ("/repos/owner/repo/actions/workflows/submissions.yml", "/repos/owner/repo/actions/workflows/wake.yml"):
        return {"updated_at": minutes_ago(60 * 24 * clock_age)}
    if path.endswith("/enable"):
        assert method == "PUT" and path.split("/")[-2] in ("submissions.yml", "wake.yml")
    if path.endswith("/labels"):
        pulls[int(path.split("/")[-2])]["labels"]["nodes"].append({"name": body["labels"][0]})
    return None


def fake_file(repo, path, ref, token=None, limit=None):
    calls.append(("FILE", path, ref))
    if isinstance(files[ref], Exception):
        raise files[ref]
    content = files[ref][os.path.basename(path)]
    if len(content) > limit:
        raise github.TooLarge()
    return content


github.call, github.raw_file = fake_call, fake_file
import submissions  # noqa: E402
import verify  # noqa: E402
import check_data  # noqa: E402
from records import records  # noqa: E402

submissions.config = lambda: settings
submissions.STATE = os.path.join(tmp, "sweep.json")
os.environ["GITHUB_OUTPUT"] = os.path.join(tmp, "output")


def fake_attestations(file, repo, sha):
    if isinstance(results.get(sha), Exception):
        raise results[sha]
    return results.get(sha)


verify.attestations = fake_attestations
verify.same_checker_as_main = lambda main: lambda commit, problem: commit == "1" * 40

fail = 0


def check(what, ok):
    global fail
    print(("ok   " if ok else "FAIL ") + what)
    fail |= not ok


def sweep():
    """One run of the Submissions workflow. Returns what each pull request was told."""
    calls.clear()
    submissions.look()
    if json.load(open(submissions.STATE))["accepted"]:
        submissions.record_all()
    submissions.finish()
    return {int(p.split("/")[-2]): b["body"] for m, p, b in calls if m == "POST" and p.endswith("/comments")}


def submit(problem, sid, author, num, program=b"(define (f x) x)\n", den=1):
    pull(1, author, f"submissions/{problem}/{sid}", program, num, den)
    return sweep().get(1, "")


def on_data(*parts):
    databranch.fetch()
    try:
        return json.loads(databranch.content("/".join(parts)))
    except subprocess.CalledProcessError:
        return None


def record_by(problem):
    """Whose submission was the first with the bound that is the record now."""
    led = on_data("problems", problem, "ledger.json")
    return next(s["account"] for s in led["submissions"] if s["bound"] == led["record"])


def mistakes(data=None):
    """The mistakes in the records: those on the data branch, or in a folder."""
    return check_data.check(records(data or databranch.DATA_DIR), databranch.boards())


# The first submission to a problem starts its board, and earns nothing.
said = submit("contains-one", "start", "erin", 55, den=2)
led = on_data("problems", "contains-one", "ledger.json")
check("the first submission sets the starting record", led["initialRecord"] == led["record"] == "55/2" and not led["balances"]
      and said.startswith("Accepted. This is the first program on `contains-one`") and not mistakes())
check("a problem without one has no record", {e["id"]: e["record"] for e in on_data("index.json")}["sort-bytes"] is None)
submit("sort-bytes", "start", "erin", START)

# After that a better one goes straight on the board.
submit("contains-one", "a", "alice", 10)
led = on_data("problems", "contains-one", "ledger.json")
check("a result on contains-one is recorded", led and led["record"] == "10")

# Every problem is recorded the same way and at once.
submit("sort-bytes", "b", "bob", 50)
led = on_data("problems", "sort-bytes", "ledger.json")
check("a result on sort-bytes is recorded at once", led and led["record"] == "50"
      and led["balances"] == [{"account": "bob", "points": str(START - 50)}])
check("the submitter heard about it, and the pull request is closed",
      any(m == "POST" and p.endswith("/issues/1/comments") and "Accepted" in b["body"] for m, p, b in calls if b) and not pulls)
check("the website is rebuilt", any(p.endswith("/pages.yml/dispatches") for _, p, _ in calls))

# The agent and the model that a file names, and names that are left out.
sys.path.append(os.path.join(ROOT, "scripts"))
import made_with  # noqa: E402

none = {"agent": None, "model": None}
for what, source, names, bad in [
    ("both names", b"; agent: Claude Code\n; model:  Claude  Opus 5 \n(define (f x) x)\n", {"agent": "Claude Code", "model": "Claude Opus 5"}, []),
    ("only a model", b"\n;; Model: qwen3:32b\n(define (f x) x)\n", {"agent": None, "model": "qwen3:32b"}, []),
    ("no names", b"; a submission\n(define (f x) x)\n", none, []),
    ("an empty line", b"; agent:\n(define (f x) x)\n", none, []),
    ("a line below the top", b"(define (f x) x)\n; agent: Claude Code\n", none, []),
    ("the first of two", b"; agent: One\n; agent: Two\n", {"agent": "One", "model": None}, []),
    ("an empty line before a filled one", b"; agent:\n; agent: One\n", {"agent": "One", "model": None}, []),
    ("markup", b"; agent: <b>x</b>\n; model: Fine 1.0\n", {"agent": None, "model": "Fine 1.0"}, ["agent"]),
    ("the guide's own placeholder", b"; agent: <your AI agent, such as Claude Code>\n", none, ["agent"]),
    ("a mention", b"; model: @someone\n", none, ["model"]),
    ("a link", b"; agent: https://example.org\n", none, ["agent"]),
    ("40 characters", b"; agent: " + b"x" * 40, {"agent": "x" * 40, "model": None}, []),
    ("41 characters", b"; agent: " + b"x" * 41, none, ["agent"]),
    ("letters that only look like English", "; agent: Сlaude".encode(), none, ["agent"]),
    ("text turned around", "; agent: a\u202eb".encode(), none, ["agent"]),
    ("bytes that are not text", b"; agent: \xff\xfe\n", none, ["agent"]),
]:
    check(f"names in the file: {what}", made_with.read(source) == (names, bad))

said = submit("contains-one", "named", "carol", 9, program=b"; agent: Claude Code\n; model: `x`\n(define (f x) x)\n")
check("the comment names the agent and says which name is left out",
      "the agent `Claude Code`." in said and "leaves out program.scm's model line" in said and "`x`" not in said)
check("the ledger is the same with or without names",
      set(on_data("problems", "contains-one", "ledger.json")["submissions"][-1])
      == set(led["submissions"][-1]))
out = os.path.join(tmp, "site")
subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "site", "build.py"), "--data", databranch.DATA_DIR,
                "--out", out], check=True)
def on_site(*path):
    return json.load(open(os.path.join(out, "data", *path)))


shown = on_site("boards", "contains-one.json")["ledger"]["submissions"]
check("the website gets both fields for every submission",
      [(s["agent"], s["model"]) for s in shown] == [(None, None), (None, None), ("Claude Code", None)])

# Both files are kept as they were sent, and the R5RS file that the checker made.
check("the board keeps the files", {n: databranch.content(f"submissions/contains-one/a/{n}")
      for n in ("program.scm", "proof.lean", "r5rs.scm")}
      == {"program.scm": b"(define (f x) x)\n", "proof.lean": b"import X\n", "r5rs.scm": R5RS.encode()})
check("GitHub's signature is kept with the record", on_data("submissions", "contains-one", "a", "signature.json") == {"signed": 1}
      and on_site("submissions", "contains-one", "0.json")[0]["signed"])

check("the records add up", not mistakes())

# Bounds with a thousand digits, by two accounts in turn: nothing is rounded, and the answer stays short.
for n in range(1, 7):
    den = 10 ** 990 + n
    pull(1, f"long{n % 2}", f"submissions/reach/n{n}", num=10 * den + 1, den=den)
    said = sweep()[1]
led = on_data("problems", "reach", "ledger.json")
check("long fractions stay exact", led["record"] == f"{10 * den + 1}/{den}" and max(len(b["points"]) for b in led["balances"]) > 4300
      and not mistakes())
check("and are told in short", "**about 10.0000**" in said and len(said) < 1000)

# What cannot be used is answered once, closed, and never recorded.
before = on_data("index.json")
C1 = "submissions/contains-one/"
late = (datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(days=4)).strftime("%Y-%m-%dT%H:%M:%SZ")
for what, want, args, changes in [
    ("a wrong program", "On the input 3", (C1 + "w",), {"num": 5, "accepted": False}),
    ("a third file", "changes 3 files", (C1 + "w",), {"num": 5, "changedFiles": 3}),
    ("a program without a proof", "changes 1 file.", (C1 + "w",), {"changedFiles": 1, "files": {"nodes": [{"path": C1 + "w/program.scm", "changeType": "ADDED"}]}}),
    ("a file with another name", "exactly two files", (C1 + "w",), {"files": {"nodes": [{"path": C1 + "w/" + n, "changeType": "ADDED"} for n in ("program.scm", "other.lean")]}}),
    ("files in two folders", "exactly two files", (C1 + "w",), {"files": {"nodes": [{"path": C1 + n, "changeType": "ADDED"} for n in ("w/program.scm", "v/proof.lean")]}}),
    ("a path that climbs", "exactly two files", ("submissions/../contains-one/w",), {}),
    ("a name with a line break", "exactly two files", (C1 + "w\n",), {}),
    ("a changed file", "adds two new files", (C1 + "a",), {"num": 5, "files": {"nodes": [{"path": C1 + "a/program.scm", "changeType": "MODIFIED"},
                                                                                    {"path": C1 + "a/proof.lean", "changeType": "ADDED"}]}}),
    ("another branch", "against the branch main", (C1 + "w",), {"num": 5, "baseRefName": "data"}),
    ("a deleted account", "no longer exists", (C1 + "w",), {"num": 5, "author": None}),
    ("a deleted fork", "no longer exists", (C1 + "w",), {"num": 5, "headRepository": None}),
    ("an unknown problem", "no problem called", ("submissions/nothing/w",), {"num": 5}),
    ("huge files", "more than 1,000 bytes together", (C1 + "w", b"x" * 995), {"num": 5}),
    ("files that are gone", "could not be read", (C1 + "w", urllib.error.HTTPError("", 404, "", {}, None)), {"opened": late}),
    ("somebody else's result", "does not belong to the account", (C1 + "w",),
     {"num": 5, "author": {"login": "mallory", "databaseId": 666}}),
    ("no result after days", "in 3 days", (C1 + "w",), {"opened": late}),
]:
    pull(1, "erin", *args, **changes)
    if not changes.get("accepted", True):
        v = results[f"{1:040x}"][0]["verificationResult"]["statement"]["predicate"]["verdict"]
        v["reason"] = "On the input 3, ~~~ @everyone" + "x" * 100000
    said = sweep().get(1, "")
    results.clear()
    check(f"{what}: answered and closed", want in said and not pulls and len(said) < 5000)
    check(f"{what}: nothing recorded", on_data("index.json") == before)
    if what == "a wrong program":
        check("its reason stays inside the code block", said.count("~~~") == 2 and "Axioms used: sorryAx" in said)

# A pull request that is not a submission is left alone.
pull(1, "erin", "README.md")
check("other pull requests are left alone", not sweep() and 1 in pulls)
pulls.clear()

# A missing result: what is said depends on what the fork's check is doing.
S7 = f"{7:040x}"
old = (datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(minutes=30)).strftime("%Y-%m-%dT%H:%M:%SZ")
new = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
pull(7, "erin", C1 + "slow", opened=old)
check("while the check is running nobody is told anything", not sweep() and 7 in pulls)
check("the queue shows it", [(w["pr"], w["waitingFor"]) for w in on_data("queue.json")["waiting"]] == [(7, "their check")])
sweep()
check("nothing new, no new commit and no rebuild", not any(p.endswith("/dispatches") for _, p, _ in calls))
fork_runs[S7] = [a_run("completed", old, new, "failure")]
check("one that just ended can still get its result", not sweep())
fork_runs[S7] = [a_run("completed", old, old, "failure")]
said = sweep().get(7, "")
check("a check that failed: it is told where to look", "ended without a result: https://github.com/someone/fork/actions/runs/1" in said and 7 in pulls)
check("and told only once", not sweep())
fork_runs[S7] = [{**a_run("queued", old, new), "run_attempt": 2}]
check("a second try is waited for", not sweep() and [x["name"] for x in pulls[7]["labels"]["nodes"]] == ["waiting"])
fork_runs[S7] = [{**a_run("completed", old, old, "failure"), "run_attempt": 2}]
check("and told again if it fails too", "runs/1/attempts/2" in sweep().get(7, ""))
for n in range(3, 9):
    fork_runs[S7] = [{**a_run("completed", old, old, "failure"), "run_attempt": n}]
    sweep()
check("but not for ever", len(told_before.pop(7)) == submissions.TELLS)
pull(7, "erin", C1 + "slow", opened=old)
fork_runs[S7] = []
told_before.clear()
said = sweep().get(7, "")
check("a check that never started: it is told how to start one", "No check has started" in said
      and "gh workflow run submit.yml -R erin/fork" in said and "{" not in said and not sweep())
pull(7, "erin", C1 + "slow")
check("but not in the first minutes", not sweep())
pull(7, "erin", C1 + "slow", num=20, opened=old)
results[S7][0]["verificationResult"]["signature"]["certificate"]["buildSignerDigest"] = "2" * 40
results[S7][0]["verificationResult"]["statement"]["predicate"]["checkerCommit"] = "2" * 40
fork_runs[S7] = [a_run("completed", old, old, "success")]
said = sweep().get(7, "")
check("a result from before the checker changed: it stays open and is told to run the check again",
      "changed after your fork checked" in said and "Re-run all jobs" in said and 7 in pulls)
del fork_runs[S7]
labels = pulls[7]["labels"]
pull(7, "erin", C1 + "slow", num=20, labels=labels)
check("then it is recorded", "does not beat" in sweep()[7] and not pulls)

# An id that somebody has already, on purpose or not.
pull(8, "erin", C1 + "a", num=21)
check("a taken id gets the pull request's number", "stored as `a.8`" in sweep()[8]
      and on_data("problems", "contains-one", "ledger.json")["submissions"][-1]["id"] == "a.8")

# The first signed result wins, whoever opened a pull request first.
pull(10, "copycat", "submissions/multiply/copy", num=30, signed="2026-12-25T10:20:00Z")
pull(11, "first", "submissions/multiply/first", num=30, signed="2026-12-25T10:00:00Z")
sweep()
led = on_data("problems", "multiply", "ledger.json")
check("a copy sent in under an older pull request gets nothing", record_by("multiply") == "first" and not led["balances"])

# A copy cannot overtake an original that waits, however many others there are and
# whatever their numbers. The copy is signed an hour later, and sent in under an old number.


def flood(problem, first, labels=()):
    for n in range(first, first + 60):
        pull(n, f"f{n % 12}-{first}", f"submissions/{problem}/x", opened=minutes_ago(200),
             labels={"nodes": [{"name": name} for name in labels]})


settings["openPerAccount"] = 5
settings["looksPerSweep"] = 4
flood("leap-year", 100)
flood("leap-year", 200, ["waiting"])
pull(20, "thief", "submissions/leap-year/copy", num=5, signed=minutes_ago(1))
pull(300, "slow", "submissions/leap-year/orig", num=5, signed=minutes_ago(20),
     labels={"nodes": [{"name": "waiting"}]})
rounds = 0
while not {"20", "300"} <= set(on_data("queue.json").get("held", {})) and rounds < 200:
    sweep()
    rounds += 1
check("with many others for the same problem both wait", rounds > 1 and {20, 300} <= set(pulls)
      and on_data("problems", "leap-year", "ledger.json") is None)
real_hold, submissions.HOLD = submissions.HOLD, datetime.timedelta(0)
sweep()
submissions.HOLD = real_hold
check("an hour later the original has the record",
      record_by("leap-year") == "slow")
check("and nothing is remembered about it", "300" not in on_data("queue.json")["held"])
pulls.clear()
settings["looksPerSweep"] = 40
flood("prime", 100)
pull(20, "thief", "submissions/prime/copy", num=5, signed=minutes_ago(1))
pull(300, "slow", "submissions/prime/orig", num=5, signed=minutes_ago(20))
sweep()
check("when one run can see all of them, the original has the record at once",
      record_by("prime") == "slow")
pulls.clear()

# A copy whose check is faster than the original's.
P = "submissions/palindrome/"
pull(1, "slow", P + "orig", opened=minutes_ago(11))
sweep()
pull(2, "thief", P + "copy", num=5, signed=minutes_ago(1), pushed=minutes_ago(10))
sweep()
check("a result waits while another one's check is running", 2 in pulls
      and [w["waitingFor"] for w in on_data("queue.json")["waiting"]] == ["their check", "a look at the others"])
pull(1, "slow", P + "orig", num=5, signed=minutes_ago(0), pushed=minutes_ago(11))
sweep()
check("the one that was pushed first has the record",
      record_by("palindrome") == "slow")
pull(1, "slow", P + "again", opened=minutes_ago(600), committed=minutes_ago(20))
pull(2, "thief", P + "copy2", num=4, signed=minutes_ago(1), pushed=minutes_ago(10))
del results[f"{1:040x}"]
sweep()
check("also while the check of a new push to an old pull request is running", 2 in pulls)
pulls.clear()
pull(1, "thief", P + "shell", num=4, signed=minutes_ago(61), pushed=minutes_ago(60 * 24 * 20))
pull(2, "slow", P + "again", num=4, signed=minutes_ago(65), pushed=minutes_ago(75))
sweep()
check("a run from weeks ago that was started again is not the first",
      on_data("problems", "palindrome", "ledger.json")["submissions"][1]["account"] == "slow")
pulls.clear()
pull(77, "idle", P + "nothing", opened=minutes_ago(200))
pull(2, "honest", P + "better", num=3, signed=minutes_ago(1))
sweep()
check("a pull request that has had no check for hours keeps nobody waiting", sorted(pulls) == [77])
pulls.clear()
for n, runs in enumerate([[], [a_run("completed", minutes_ago(30), minutes_ago(25), "failure")], [a_run("in_progress", minutes_ago(2))]]):
    pull(77, "idle", P + "nothing", opened=minutes_ago(30))
    fork_runs[f"{77:040x}"] = runs
    pull(2, "honest", P + f"better{n}", num=300 - n, den=101, signed=minutes_ago(1), pushed=minutes_ago(4))
    sweep()
    check(f"nor does one whose check {['never started', 'failed a while ago', 'started later'][n]}", sorted(pulls) == [77])
    pulls.clear()
pull(77, "unlucky", P + "nothing", opened=minutes_ago(30))
fork_runs[f"{77:040x}"] = [a_run("completed", minutes_ago(30), minutes_ago(10), "failure")]
pull(2, "thief", P + "nothing2", num=2, signed=minutes_ago(1), pushed=minutes_ago(4))
sweep()
check("the author of a check that has just failed gets a moment to start it again", sorted(pulls) == [2, 77])
pulls.clear()
fork_runs.clear()

# Tricks to get ahead of a result that everybody can see waiting.
P = "submissions/josephus/"
results.clear()
pull(1, "thief", P + "idle", opened=minutes_ago(30))
pull(2, "slow", P + "orig", num=5, signed=minutes_ago(5), pushed=minutes_ago(20))
sweep()
pull(3, "thief", P + "copy", num=5, signed=minutes_ago(1), pushed=minutes_ago(4))
sweep()
check("a copy waits behind the one that waits", {2, 3} <= set(pulls))
pull(1, "thief", P + "idle", opened=minutes_ago(300), committed="2099-01-01T00:00:00Z")
sweep()
check("a commit from the future holds nobody up", record_by("josephus") == "slow")
pull(1, "thief", P + "idle", opened=minutes_ago(300), committed="30000-01-01T00:00:00Z")
pull(2, "honest", P + "next", num=4, signed=minutes_ago(1))
check("nor does a date that is none", "Accepted" in sweep()[2])
pulls.clear()
settings["perAccountPerDay"] = 0
pull(1, "slow", P + "bit", num=399, den=100, signed=minutes_ago(9))
sweep()
check("a small step over the daily limit waits", 1 in pulls)
settings["perAccountPerDay"] = 1
ledgers = submissions.recorded_today
submissions.recorded_today = lambda: ({ACCOUNTS["slow"]: (1, 1)}, 0)
pull(2, "thief", P + "bitcopy", num=399, den=100, signed=minutes_ago(3))
sweep()
submissions.recorded_today = ledgers
settings["perAccountPerDay"] = 3
check("but not until a copy has the record",
      [s["account"] for s in on_data("problems", "josephus", "ledger.json")["submissions"]][2] == "slow")
pulls.clear()
real_record, tries = submissions.record.record, []


def fails_once(repo, sub, files):
    tries.append(sub["pr"])
    if len(tries) == 1:
        raise OSError("GitHub had a hiccup")
    return real_record(repo, sub, files)


submissions.record.record = fails_once
pull(1, "slow", P + "three", num=3, signed=minutes_ago(9))
pull(2, "thief", P + "threecopy", num=3, signed=minutes_ago(3))
try:
    sweep()
except SystemExit:
    pass
check("when the first cannot be recorded, a copy is not recorded either", tries == [1] and {1, 2} <= set(pulls))
sweep()
submissions.record.record = real_record
check("and the first is next time", tries[1] == 1 and 1 not in pulls and [s["account"] for s in
      on_data("problems", "josephus", "ledger.json")["submissions"] if s["bound"] == "3"][0] == "slow")
pulls.clear()

# A result that waits and can then not be read any more, as when its signature was deleted.
flood("rule-30", 100)
settings["looksPerSweep"] = 4
pull(1, "gone", "submissions/rule-30/gone", num=5, signed=minutes_ago(100), labels={"nodes": [{"name": "waiting"}]})
rounds, real_hold, submissions.HOLD = 0, submissions.HOLD, datetime.timedelta(hours=2)
while "1" not in on_data("queue.json")["held"] and rounds < 200:
    sweep()
    rounds += 1
submissions.HOLD = real_hold
for n in range(100, 160):
    del pulls[n]
results[pulls[1]["headRefOid"]] = RuntimeError("the signed results could not be read")
pull(2, "honest", "submissions/rule-30/real", num=6, signed=minutes_ago(70))
sweep()
check("the earlier one of two is waited for", 2 in pulls and "1" in on_data("queue.json")["held"])
real_remember, submissions.REMEMBER = submissions.REMEMBER, datetime.timedelta(minutes=90)
sweep()
submissions.REMEMBER = real_remember
check("but not for ever", 2 not in pulls and 1 in pulls)
settings.update(looksPerSweep=10, openPerAccount=3)
pulls.clear()

# A run that stops between the record and the answer is finished by the next one.
real = submissions.close
submissions.close = lambda *a: (_ for _ in ()).throw(OSError("the machine stopped"))
pull(12, "gina", C1 + "halfway", num=8)
try:
    sweep()
    check("a run with a failure is red", False)
except SystemExit as err:
    check("a run with a failure is red", "1 accepted submissions" in str(err))
submissions.close = real
mid = on_data("problems", "contains-one", "ledger.json")
check("it goes behind the others", pulls[12]["labels"]["nodes"])
check("the next run finishes it", "Accepted" in sweep()[12] and not pulls
      and on_data("problems", "contains-one", "ledger.json") == mid)

# One pull request that breaks something does not stop the others.
pull(13, "hank", C1 + "poison", RuntimeError("boom"))
pull(14, "ivy", C1 + "fine", num=7)
try:
    sweep()
except SystemExit:
    pass
check("one that breaks does not stop the others", on_data("problems", "contains-one", "ledger.json")["record"] == "7" and 14 not in pulls)
pulls.clear()

# A crowd. Whatever comes in, one run does a fixed amount of work and nobody is hidden.
settings["looksPerSweep"] = 5
for n in range(100, 700):
    pull(n, "flood", f"submissions/sort-four/f{n}", opened=minutes_ago(30))
for n in range(700, 900):
    pull(n, f"sock{n}", f"submissions/sort-four/s{n}")
    pulls[n]["labels"]["nodes"].append({"name": "waiting"})
pull(900, "honest", "submissions/sort-four/honest", num=20)
told = sweep()
check("an honest one is not stuck behind 800 others", on_data("problems", "sort-four", "ledger.json") and 900 not in pulls)
check(f"800 others cost {len(calls)} requests, not thousands", len(calls) < 60 and len(told) <= 5)
check("the queue file stays small", len(on_data("queue.json")["waiting"]) == 100 and on_data("queue.json")["count"] > 700)
sweep()
check("one account's extra pull requests are closed", sum(p["author"]["login"] == "flood" for p in pulls.values()) < 600)
left = 90
told = sweep()
check("with few requests left it stops asking", not told and not any(m in ("FILE", "PATCH") for m, _, _ in calls))
left = 1000
pulls.clear()

# Two accounts with as many pull requests as they can have, and never a check.
settings["looksPerSweep"], settings["openPerAccount"] = 20, 10
for n in range(100, 120):
    pull(n, f"idle{n % 2}", f"submissions/sort-four/i{n}", opened=minutes_ago(60))
    fork_runs[f"{n:040x}"] = []
sweep()
sweep()
check(f"many that never start a check cost {len(calls)} requests a run", len(calls) <= 35 and len(pulls) == 20)
pull(1, "honest", "submissions/sort-four/busy", num=19)
check("and keep nobody waiting", "Accepted" in sweep()[1])
fork_runs.clear()
pulls.clear()
# The same, but their checks are kept from ending, and an hour in which the clock never misses.
for n in range(100, 120):
    pull(n, f"idle{n % 2}", f"submissions/sort-four/i{n}", opened=minutes_ago(60))
real_att, asked = verify.attestations, [0]
verify.attestations = lambda *a: (asked.append(1), real_att(*a))[1]
for run in range(24):
    rest = 3600 - 150 * run
    asked.clear()
    sweep()
    left -= len(asked) + sum(p not in ("/graphql", "/rate_limit") for _, p, _ in calls)
pull(1, "honest", "submissions/sort-four/busier", num=18)
said = [sweep().get(1, "") for _ in range(2)]
check(f"nor can they use up an hour's requests, of which {left} are left", left > submissions.SPARE and "Accepted" in "".join(said))
verify.attestations, left, rest = real_att, 1000, 0
settings["looksPerSweep"], settings["openPerAccount"] = 5, 3
fork_runs.clear()
pulls.clear()

# More unrelated pull requests than are read at all, and one that GitHub cannot list.
for n in range(1000, 4000):
    pull(n, "noise", "README.md")
pull(4000, "honest", "submissions/sort-four/late", num=10)
sweep()
check("a new one is seen behind 3,000 others", 4000 not in pulls)
pull(2500, "honest", "submissions/sort-four/hidden", num=9, labels={"nodes": [{"name": "waiting"}]})
sweep()
check("and one that waits is seen in the middle of them", 2500 not in pulls)
pulls.clear()
for n in range(1, 60):
    pull(n, f"x{n}", "README.md", monstrous=n == 30)
pull(60, "honest", "submissions/sort-four/later", num=8)
sweep()
check("one that GitHub cannot list does not hide the others", 60 not in pulls)
pulls.clear()

# One that can be neither answered nor recorded keeps nobody else waiting, and is closed.
settings["looksPerSweep"] = 2
real_call = github.call


def no_comments(method, path, body=None, token=None, **patience):
    if method == "POST" and path.endswith("/comments") and int(path.split("/")[-2]) < 10:
        raise urllib.error.HTTPError("", 403, "", {}, None)
    return real_call(method, path, body, token, **patience)


github.call = no_comments
for n in range(1, 9):
    pull(n, f"y{n}", "submissions/nothing/x")
pull(20, "honest", "submissions/sort-four/latest", num=7)
for _ in range(6):
    sweep()
check("pull requests that nobody can comment on are closed all the same", not pulls)
github.call = real_call

# GitHub answers only in part.
pull(1, "nora", "submissions/sort-four/part", num=6)
broken["errors"] = [{"message": "Something went wrong"}]
check("a partial answer closes nothing", not sweep() and 1 in pulls)
broken.clear()
check("and the next run goes on", "Accepted" in sweep()[1])

# A pull request that was recorded, opened again with another file.
pull(1, "nora", "submissions/sort-four/part", program=b"(define (g x) x)\n", num=5)
check("a recorded pull request does not take other files", "Open a new one" in sweep()[1] and not pulls
      and on_data("problems", "sort-four", "ledger.json")["record"] == "6")

# When GitHub says to stop, the run stops and nothing is lost.


def busy(*a, **k):
    calls.append(("FILE", "", ""))
    raise github.Busy()


settings["looksPerSweep"] = 10
real_file, github.raw_file = github.raw_file, busy
for n in range(1, 9):
    pull(n, f"z{n}", f"submissions/fewest-coins/z{n}", num=1000 >> n)
sweep()
check("GitHub is busy: the run stops asking", sum(m == "FILE" for m, _, _ in calls) == 1 and len(pulls) == 8)
github.raw_file = real_file
sweep()
check("and the next one goes on", not pulls)

# The limits for a day.
R = "submissions/sort-bits/"
pull(1, "jane", R + "first", num=1000)
sweep()
settings["openPerAccount"] = 9
settings["othersPerDay"] = submissions.recorded_today()[1]
for n in range(2, 6):
    pull(n, "jane", f"{R}j{n}", num=1000 - n)
pull(6, "owner", "submissions/count-ones/own", num=10 ** 6)
told = sweep()
check("an account over its daily limit waits, the owner does not",
      sorted(pulls) == [5] and "waits" in told[5] and on_data("queue.json")["waiting"][0]["waitingFor"] == "daily limit")
renamed = {**pulls[5], "author": {"login": "janet", "databaseId": ACCOUNTS["jane"]}}
pulls[5] = renamed
check("another name for the same account does not help", not sweep() and 5 in pulls)
pull(7, "jane", R + "leap", num=900)
check("a real step is recorded all the same", "Accepted" in sweep()[7])
pull(8, "jane", R + "long", num=800 * 10 ** 100 + 1, den=10 ** 100)
sweep()
check("but not one with a very long fraction", 8 in pulls)
pulls.pop(8)
settings["mostPerAccountPerDay"] = submissions.recorded_today()[0][ACCOUNTS["jane"]][1]
pull(9, "jane", R + "one-more", num=890)
sweep()
check("and there is a limit for all of an account's results", 9 in pulls)
settings["mostPerAccountPerDay"] = 1000
pulls.pop(9)
pulls.clear()
pull(1, "kim", R + "k1", num=900)
pull(2, "lee", R + "k2", num=899)
told = sweep()
check("a day's worth of results that beat nothing: the next one waits", sorted(pulls) == [1] and "accepted" in told[1])
check("and the smallest step still goes through", on_data("problems", "sort-bits", "ledger.json")["record"] == "899")
pulls.clear()

# An account that takes over a name does not take over its points.
ACCOUNTS["lee"] = 9999
pull(1, "Lee", R + "k3", num=880)
pulls[1]["author"]["databaseId"], pulls[1]["headRepository"]["databaseId"] = 9999, 99990
cert = results[pulls[1]["headRefOid"]][0]["verificationResult"]["signature"]["certificate"]
cert.update(sourceRepositoryIdentifier="99990", sourceRepositoryOwnerIdentifier="9999")
sweep()
check("a name that changed hands gets its own line",
      {"lee", "Lee#9999"} <= {b["account"] for b in on_data("problems", "sort-bits", "ledger.json")["balances"]})

# GitHub does not answer about a result: that is not "no result", however old it is.
pull(1, "mia", R + "m", num=870, opened=late)
real_att, verify.attestations = verify.attestations, lambda *a: (_ for _ in ()).throw(RuntimeError("GitHub did not answer"))
sweep()
check("GitHub does not answer: nothing is closed", 1 in pulls)
verify.attestations = real_att
check("and it is recorded once GitHub does", "Accepted" in sweep()[1])

# The website is built again when GitHub lost the request for it or the build failed.
for what, builds, again in [("the request got lost", [], True), ("the build failed", [("2099-01-01T00:00:00Z", "failure")], True),
                            ("a later build failed", [("2099-01-01T00:00:00Z", "success"), ("2099-01-02T00:00:00Z", "failure")], True),
                            ("it was built before the change", [("2000-01-01T00:00:00Z", "success")], True),
                            ("it is being built", [("2099-01-01T00:00:00Z", None)], False),
                            ("it is built", [("2099-01-01T00:00:00Z", "success")], False)]:
    sweep()
    site_builds[:] = [{"created_at": t, "conclusion": c} for t, c in builds]
    sweep()
    check(f"the website, {what}: {'built again' if again else 'left alone'}", again == any(p.endswith("/pages.yml/dispatches") for _, p, _ in calls))

# The clocks are renewed now and then, and not all the time.
sweep()
check("clocks that are new are left alone", not any(p.endswith("/enable") for _, p, _ in calls))
clock_age = 21
sweep()
check("old ones are renewed", [p.split("/")[-2] for _, p, _ in calls if p.endswith("/enable")] == ["submissions.yml", "wake.yml"])
clock_age = 1

# One run stays while a check is running, and looks again as soon as it has ended.
slept = []


def sleep(seconds):
    slept.append(seconds)
    clock[0] += seconds
    for at, act in events:
        if len(slept) == at:
            act()


def a_whole_run(*acts):
    slept.clear()
    calls.clear()
    events[:] = acts
    submissions.run()
    return [b["body"] for m, p, b in calls if m == "POST" and p.endswith("/comments")]


clock, events, submissions.main_moved = [0.0], [], lambda: len(slept) in moves
moves = []
results.clear()
submissions.time = type("Clock", (), {"monotonic": staticmethod(lambda: clock[0]), "sleep": staticmethod(sleep)})
pull(1, "owner", C1 + "stay", opened=minutes_ago(2))


def ended(num=None):
    def act():
        fork_runs[f"{1:040x}"] = [a_run("completed", minutes_ago(2), minutes_ago(0), "success")]
        if num:
            pull(1, "owner", C1 + "stay", num=num, opened=minutes_ago(2))
    return act


said = a_whole_run((4, ended(500)))
check("a run stays for a check that is running and records it at once", len(slept) == 4 and "Accepted" in said[0] and not pulls)
check("with nothing to wait for it does not stay", not a_whole_run() and not slept)
fork_runs.clear()
results.clear()
pull(1, "owner", C1 + "stay2", opened=minutes_ago(2))
a_whole_run()
check("it does not stay for ever", sum(slept) == submissions.STAY and 1 in pulls)
looks = []
real_look, submissions.look = submissions.look, lambda: (looks.append(1), real_look())
a_whole_run(*[(n, lambda n=n: pull(100 + n, "noise", "README.md")) for n in range(1, 40)])
check("new pull requests make it look again, but only so often", len(looks) == submissions.AGAINS)
submissions.look = real_look
pull(1, "owner", C1 + "stay2", opened=minutes_ago(45))
check("nor does it stay for a check that takes long", a_whole_run() == [] and not slept)
pull(1, "owner", C1 + "stay2", opened=minutes_ago(2))
left = submissions.RESERVE
a_whole_run()
check("nor when it would use up the requests of the runs after it", not slept)
left = 1000
moves.append(3)
a_whole_run((3, ended(400)))
check("it leaves when main has changed, for instance to pause", len(slept) == 3 and 1 in pulls)
moves[:] = [0]
check("and then records nothing that the old checker accepted", not a_whole_run() and 1 in pulls
      and on_data("queue.json")["waiting"][0]["waitingFor"] == "its turn")
moves.clear()
check("which the next run does", "Accepted" in a_whole_run()[0])
submissions.time = real_time
pulls.clear()

# The pause.
settings["paused"] = True
pull(1, "mia", C1 + "paused", num=6)
check("paused: nothing is recorded or said", not sweep() and on_data("queue.json")["paused"]
      and on_data("queue.json")["waiting"][0]["waitingFor"] == "pause")
settings["paused"] = False
check("resumed: it is recorded", "Accepted" in sweep()[1])

# Damaged records are noticed, so they never replace the published site.
check("after all that the records add up", not mistakes())
copy = os.path.join(tmp, "copy")
subprocess.run(["git", "clone", "-q", "-b", "data", remote, copy], check=True)
shutil.rmtree(os.path.join(copy, ".git"))
path = os.path.join(copy, "problems", "contains-one", "ledger.json")
check("so do those in a plain folder", not mistakes(copy))
good = open(path).read()
for what, change in [
    ("a changed balance", lambda d: d["balances"][0].update(points="999")),
    ("a lowered bound", lambda d: d["submissions"][-1].update(bound="1", recordAfter="1")),
    ("a missing entry", lambda d: d["submissions"].pop(1)),
    ("a changed record", lambda d: d.update(record="1")),
    ("one checker only", lambda d: d["submissions"][0]["verdict"].update(checkers=["Lean"])),
]:
    d = json.loads(good)
    change(d)
    with open(path, "w") as f:
        json.dump(d, f)
    check(f"noticed in the records: {what}", bool(mistakes(copy)))
with open(path, "w") as f:
    f.write(good)
gone = os.path.join(copy, "submissions", "contains-one", "a", "proof.lean")
os.rename(gone, gone + "x")
check("noticed in the records: a missing file", bool(mistakes(copy)))

# A false record is taken off, and the others are judged as if it had never been there.
os.rename(gone + "x", gone)
led = json.loads(good)
false = next(s for s in led["submissions"] if s["points"] != "0")
take_down = [sys.executable, os.path.join(ROOT, "scripts", "ci", "take_down.py"), copy, "contains-one", false["id"]]
check("a false record can be taken off", subprocess.run(take_down).returncode == 0)
new = json.load(open(path))
check("and the points are worked out again", len(new["submissions"]) == len(led["submissions"]) - 1
      and new["submissions"][0]["recordBefore"] == new["initialRecord"] and new["record"] == led["record"]
      and not mistakes(copy))
take_down[-1] = new["submissions"][0]["id"]
subprocess.run(take_down, check=True)
new = json.load(open(path))
check("when the first one is taken off, the next one starts the board", new["initialRecord"] == new["submissions"][0]["bound"] and new["submissions"][0]["points"] == "0"
      and not mistakes(copy))
spec = importlib.util.spec_from_file_location("take_down", take_down[1])
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)
again = replay.replay({"initialRecord": "100", "record": "90", "submissions": [
    {"id": i, "account": i, "bound": b} for i, b in (("false", "100"), ("next", "90"), ("same", "100"))]}, "false")
check("and no points are left that were measured from it", again["issued"] == "0" and again["initialRecord"] == again["record"] == "90")
take_down[-1] = "nobody"
check("one that is not there cannot", subprocess.run(take_down, capture_output=True).returncode != 0)

# A closed problem keeps its records, and nothing new gets on its board.
own = os.path.join(tmp, "main-with-a-closed-board")
shutil.copytree(ROOT, own, ignore=shutil.ignore_patterns(".git", ".lake", "submissions"))
subprocess.run(["git", "init", "-q", own], check=True)
subprocess.run(["git", "-C", own, "-c", "user.name=x", "-c", "user.email=x", "commit", "-q", "--allow-empty", "-m", "x"], check=True)
close_it = [sys.executable, os.path.join(own, "scripts", "close-problem.py"), "contains-one", "It missed a case.", "--next", "sort-bytes"]
subprocess.run(close_it, check=True)
check("a board is closed only once", subprocess.run(close_it, capture_output=True).returncode != 0)
databranch.MAIN_DIR = own
kept = on_data("problems", "contains-one", "ledger.json")
check("the records with a closed board add up", kept["submissions"] and not mistakes())
said = submit("contains-one", "late", "alice", 1)
check("a closed board takes nothing new and says why", "is closed: It missed a case. The problem goes on as sort-bytes." in said and not pulls
      and on_data("problems", "contains-one", "ledger.json") == kept)
submit("sort-bytes", "after", "alice", 7)
check("the other boards go on", on_data("problems", "sort-bytes", "ledger.json")["submissions"][-1]["id"] == "after")
subprocess.run([sys.executable, os.path.join(own, "scripts", "site", "build.py"), "--data", databranch.DATA_DIR, "--out", out], check=True)
shown = on_site("boards", "contains-one.json")
check("the website shows the closed board with its records", on_site("site.json")["closed"][0]["id"] == "contains-one"
      and shown["closed"]["nextTitle"] == next(p["title"] for p in databranch.problems() if p["id"] == "sort-bytes")
      and [s["id"] for s in shown["ledger"]["submissions"]] == [s["id"] for s in kept["submissions"]]
      and "goes on as sort-bytes" in open(os.path.join(out, "agents", "contains-one.txt")).read())
databranch.MAIN_DIR = ROOT

# Starting anew empties the boards in one more commit, and forgets nothing.
databranch.fetch()
restart = [sys.executable, os.path.join(ROOT, "scripts", "ci", "start_boards.py"), "A test."]
ran = {"env": {**os.environ, "DATA_REMOTE": "file://" + remote}}
check("it has to be told which boards", subprocess.run(restart, capture_output=True, **ran).returncode != 0)
kept = on_data("problems", "contains-one", "ledger.json")
subprocess.run([*restart, "sort-bytes"], check=True, **ran)
databranch.fetch()
check("one board starts anew, and the others stay", on_data("problems", "sort-bytes", "ledger.json") is None and "sort-bytes" not in databranch.git("ls-files", capture=True).stdout
      and kept["submissions"] and on_data("problems", "contains-one", "ledger.json") == kept and not mistakes())
before = databranch.git("rev-parse", "HEAD", capture=True).stdout.strip()
subprocess.run([*restart, "--all"], check=True, **ran)
index = on_data("index.json")
check("every board starts anew", [(e["id"], e["record"], e["issued"], e["submissions"]) for e in index]
      == [(p["id"], None, "0", 0) for p in databranch.problems()]
      and sorted(os.listdir(databranch.DATA_DIR)) == [".git", "README.md", "index.json"]
      and not mistakes())
check("on top of what was there", subprocess.run(["git", "-C", remote, "rev-parse", "data^"], capture_output=True, text=True).stdout.strip() == before)
check("and a first record gets on a board", "Accepted" in submit("reach", "first", "alice", 5)
      and [s["id"] for s in on_data("problems", "reach", "ledger.json")["submissions"]] == ["first"])

# An unreachable data branch is not an empty one.
subprocess.run(["git", "-C", databranch.DATA_DIR, "remote", "set-url", "origin", os.path.join(tmp, "nowhere.git")], check=True)
try:
    databranch.fetch()
    check("an unreachable data branch stops the run", False)
except RuntimeError:
    check("an unreachable data branch stops the run", True)
sys.exit(fail)
