"""Record all starting programs on a copy of the data branch, and compare every number before and after."""
import json, os, subprocess, sys, tempfile, copy
root, log, tool = os.path.abspath(sys.argv[1]), sys.argv[2], os.path.abspath(sys.argv[3])
tmp = tempfile.mkdtemp()
bare = os.path.join(tmp, "data.git")
subprocess.run(["git", "clone", "-q", "--bare", "--single-branch", "-b", "data", sys.argv[4], bare], check=True)
os.environ.update(MAIN_DIR=root, DATA_DIR=os.path.join(tmp, "data"), DATA_REMOTE=bare, LEDGER_TOOL=tool)
sys.path.insert(0, os.path.join(root, "scripts", "ci"))
import databranch as data, record, check_data
got = {l.split()[0]: l.split()[2] for l in open(log) if " True " in l}
problems = {p["id"]: p for p in data.problems()}
assert set(got) == set(problems), set(problems) - set(got)
assert all(got[i] == problems[i]["initialRecord"] for i in got), "a bound differs"
data.fetch()
def numbers():
    out = {}
    for p in data.boards():
        f = data.path("problems", p["id"], "ledger.json")
        l = json.load(open(f)) if os.path.exists(f) else {"initialRecord": p["initialRecord"], "record": p["initialRecord"], "issued": "0", "balances": [], "submissions": []}
        out[p["id"]] = l
    return out
os.chdir(tmp)
before = numbers()
like = before["sort-bytes"]["submissions"][0]["verdict"]
for n, pid in enumerate(problems):
    folder = os.path.join(root, "move", pid)
    files = {f: open(os.path.join(folder, f), "rb").read() for f in ("program.scm", "proof.lean")}
    files["r5rs.scm"] = b"x"
    v = {**like, "problem": pid, "bound": got[pid]}
    e, sha = data.commit_and_push(lambda: record.apply(pid, "starting-program", files, {"x": 1}, v, "ottojung", 121908118, str(1000 + n), "c" * 40, "2026-12-27T02:00:00Z"), lambda e: "x")
    assert e["points"] == "0", e
after = numbers()
for pid in problems:
    b, a = before[pid], after[pid]
    assert all(a[k] == b[k] for k in ("initialRecord", "record", "issued", "balances")), pid
    assert a["submissions"][:-1] == b["submissions"] and a["submissions"][-1]["id"] == "starting-program", pid
print("40 recorded; record, starting record, points and all earlier entries unchanged;", check_data.check(data.DATA_DIR, data.boards()) or "the records add up")
