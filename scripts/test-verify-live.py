"""Check a real signed result end to end with GitHub, as the recording job does.

The check workflow ran once on Dec 24, 2026, in this repository, on a branch
holding the file in scripts/ci/live-check as submissions/contains-one/live-check
(commit 72d4d89). The signature is for that file's exact bytes. Its result is kept by GitHub's attestations. This asks
`gh attestation verify` for it, then judges it with verify.py, except for the
comparison with today's main, since main has moved on since then. It shows that
verify.py reads GitHub's real output correctly. Needs GH_TOKEN.

    python3 scripts/test-verify-live.py
"""

import json
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "ci"))
import verify  # noqa: E402

FILE = "scripts/ci/live-check/Submission.lean"
PR = {"head_repo": "ottojung/BetterBound", "head_repo_id": "1490452285",
      "head_sha": "72d4d8934e8aaf7c5737fef05a02c09faa1066c0", "author_id": "121908118",
      "problem": "contains-one", "id": "live-check", "path": "submissions/contains-one/live-check/Submission.lean"}
DIGEST = "6fd5cc9597f5b67967dba61aa0e1b20c09d4ec786ce2f2feb9072b1b496a0a71"

results = verify.attestations(FILE, PR["head_repo"], PR["head_sha"])
state, p, _, why = verify.decide(results, PR, DIGEST, lambda commit: True)
print(state, why, p and {k: v for k, v in p["verdict"].items() if k != "r5rs"})
ok = state == "accepted" and p["verdict"]["num"] == 13 and len(p["verdict"]["checkers"]) == 2
# The same result offered to someone else's pull request is refused.
state2, _, _, why2 = verify.decide(results, {**PR, "author_id": "1"}, DIGEST, lambda commit: True)
print(state2, why2)
ok = ok and state2 == "invalid" and "does not belong" in why2
# The signature that is stored with a record is enough by itself.
with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
    json.dump(verify.signature(results, p), f)
    f.flush()
    alone = subprocess.run(["gh", "attestation", "verify", FILE, "--repo", PR["head_repo"], "--bundle", f.name,
                            "--cert-identity", verify.SIGNER_URI, "--predicate-type", verify.TYPE], capture_output=True, text=True)
print("the stored signature alone:", alone.returncode, alone.stderr[-500:])
ok = ok and alone.returncode == 0
sys.exit(0 if ok else 1)
