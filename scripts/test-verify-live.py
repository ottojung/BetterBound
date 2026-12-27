"""Check a real signed result as the recording job does: the newest record on the data branch.

    python3 scripts/test-verify-live.py DATA

DATA is as in scripts/ci/records.py.

The signature that is kept with a record is enough by itself, also when the copy in the
submitter's fork is gone. This has GitHub's command line, gh, check it, and then judges what gh
says with verify.py, as if the pull request were still open. Main may have moved on, so the
comparison with today's checker is left out. It shows that verify.py reads GitHub's real output
correctly. With no signed record there is nothing to do. Needs GH_TOKEN.
"""

import json
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "ci"))
import verify  # noqa: E402
from records import records  # noqa: E402


data = records(sys.argv[1])
boards = [name for name in data.names if name.startswith("problems/")]
signed = [(s["recordedAt"], f"submissions/{led['problem']}/{s['id']}", s) for led in map(json.loads, data.many(boards))
          for s in led["submissions"] if f"submissions/{led['problem']}/{s['id']}/signature.json" in data.names]
if not signed:
    print("no record is signed yet")
    sys.exit()
_, source, record = max(signed, key=lambda x: x[:2])
NAMES = ["program.scm", "proof.lean", "signature.json"]
files = dict(zip(NAMES, data.many([f"{source}/{name}" for name in NAMES])))
folder = tempfile.mkdtemp()
for name in NAMES:
    with open(os.path.join(folder, name), "wb") as f:
        f.write(files[name])
del files["signature.json"]
fork = record["verdict"]["exportRun"].removeprefix("https://github.com/").split("/actions/")[0]
out = subprocess.run(["gh", "attestation", "verify", os.path.join(folder, "proof.lean"), "--repo", fork, "--bundle", os.path.join(folder, "signature.json"),
                      "--cert-identity", verify.SIGNER_URI, "--deny-self-hosted-runners", "--predicate-type", verify.TYPE,
                      "--format", "json"], capture_output=True, text=True)
if out.returncode:
    sys.exit(f"FAIL {source}: {out.stderr[-2000:]}")
results = json.loads(out.stdout)
cert = results[0]["verificationResult"]["signature"]["certificate"]
problem, sid = source.split("/")[1:]
pr = {"head_repo": cert["sourceRepositoryURI"].removeprefix("https://github.com/"), "head_repo_id": cert["sourceRepositoryIdentifier"],
      "head_sha": cert["sourceRepositoryDigest"], "author_id": str(record["accountId"]), "problem": problem, "id": sid.split(".")[0]}
fail = 0
for what, want, args in [("a real result", "accepted", (pr, files)),
                         ("in someone else's pull request", "invalid", ({**pr, "author_id": "1"}, files)),
                         ("beside another program", "invalid", (pr, {**files, "program.scm": b"(define (f x) x)"}))]:
    state, _, _, why = verify.decide(results, args[0], verify.digests(args[1]), lambda commit, problem: True)
    print(f"{'ok  ' if state == want else 'FAIL'} {source}, {what}: {state} {why}")
    fail |= state != want
sys.exit(fail)
