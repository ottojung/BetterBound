"""Hostile tests for scripts/ci/verify.py, the check of a signed result.

GitHub's own part (the signature, the signer workflow, the machine, the source
commit) is checked by `gh attestation verify`, whose flags this test also
checks. Here each case takes a valid verified result and changes one thing a
cheating submitter might try, and checks that it is refused for that reason.

    python3 scripts/test-verify.py
"""

import copy
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "ci"))
import verify  # noqa: E402

FILES = {"program.scm": "a" * 64, "proof.lean": "e" * 64}
SIGNER_SHA = "1" * 40
PR = {"head_repo": "alice/BetterBound", "head_repo_id": "777", "head_sha": "c" * 40,
      "author_id": "42", "problem": "sort-bytes", "id": "quick"}


def subjects(files):
    return [{"name": name, "digest": {"sha256": digest}} for name, digest in files.items()]


def good():
    return {"verificationResult": {
        "signature": {"certificate": {
            "buildSignerURI": f"https://github.com/{verify.SIGNER}@refs/heads/main",
            "buildSignerDigest": SIGNER_SHA, "runnerEnvironment": "github-hosted",
            "sourceRepositoryURI": "https://github.com/alice/BetterBound", "sourceRepositoryIdentifier": "777",
            "sourceRepositoryOwnerIdentifier": "42", "sourceRepositoryDigest": "c" * 40}},
        "verifiedTimestamps": [{"timestamp": "2026-12-24T20:00:00Z"}],
        "statement": {"predicateType": verify.TYPE, "subject": subjects(FILES),
                      "predicate": {"problem": "sort-bytes", "id": "quick", "files": FILES, "checkerCommit": SIGNER_SHA,
                                    "lean": "Lean 4.37.0", "mathlib": "m", "exportSha256": "e", "run": "https://github.com/x",
                                    "verdict": {"accepted": True, "problem": "sort-bytes", "bound": "9"}}}}}


def change(path, value):
    r = good()
    node = r["verificationResult"]
    for k in path[:-1]:
        node = node[k]
    node[path[-1]] = value
    return r


cert, pred = ["signature", "certificate"], ["statement", "predicate"]
same = lambda c: c == SIGNER_SHA
cases = [
    ("a result of another kind", change(["statement", "predicateType"], "https://slsa.dev/provenance/v1"), "not a Better Bound check result"),
    ("signed by the submitter's own workflow", change(cert + ["buildSignerURI"], "https://github.com/alice/BetterBound/.github/workflows/check.yml@refs/heads/main"), "not signed by the check workflow"),
    ("signed by a look-alike repository", change(cert + ["buildSignerURI"], "https://github.com/ottojung/BetterBound-evil/.github/workflows/check.yml@x"), "not signed by the check workflow"),
    ("signed by our file at a commit of the submitter's", change(cert + ["buildSignerURI"], f"https://github.com/{verify.SIGNER}@" + SIGNER_SHA), "not signed by the check workflow"),
    ("signed by our file in a pull request", change(cert + ["buildSignerURI"], f"https://github.com/{verify.SIGNER}@refs/pull/9/merge"), "not signed by the check workflow"),
    ("signed by our file on another branch", change(cert + ["buildSignerURI"], f"https://github.com/{verify.SIGNER}@refs/heads/main2"), "not signed by the check workflow"),
    ("signed by our file at a tag called main", change(cert + ["buildSignerURI"], f"https://github.com/{verify.SIGNER}@refs/tags/main"), "not signed by the check workflow"),
    ("made on the submitter's own machine", change(cert + ["runnerEnvironment"], "self-hosted"), "GitHub's own machines"),
    ("made in another repository", change(cert + ["sourceRepositoryURI"], "https://github.com/bob/BetterBound"), "another repository"),
    ("a repository renamed to look the same", change(cert + ["sourceRepositoryIdentifier"], "778"), "another repository"),
    ("borrowed from someone else's copy", change(cert + ["sourceRepositoryOwnerIdentifier"], "43"), "does not belong to the account"),
    ("made for an older commit", change(cert + ["sourceRepositoryDigest"], "d" * 40), "another commit"),
    ("about another program", change(["statement", "subject"], subjects({**FILES, "program.scm": "b" * 64})), "other files"),
    ("about another proof", change(["statement", "subject"], subjects({**FILES, "proof.lean": "b" * 64})), "other files"),
    ("about the proof alone", change(["statement", "subject"], subjects({"proof.lean": "e" * 64})), "other files"),
    ("about a third file too", change(["statement", "subject"], subjects({**FILES, "more.lean": "e" * 64})), "other files"),
    ("the files changed places", change(["statement", "subject"], subjects({"program.scm": "e" * 64, "proof.lean": "a" * 64})), "other files"),
    ("statement about another program", change(pred + ["files"], {**FILES, "program.scm": "b" * 64}), "other files"),
    ("statement about another proof", change(pred + ["files"], {**FILES, "proof.lean": "b" * 64}), "other files"),
    ("replayed for another problem", change(pred + ["problem"], "contains-one"), "another problem"),
    ("replayed under another id", change(pred + ["id"], "other"), "another problem"),
    ("statement names another checker", change(pred + ["checkerCommit"], "2" * 40), "names another checker"),
    ("checked by an old checker", change(cert + ["buildSignerDigest"], "3" * 40), "names another checker"),
    ("malformed verdict", change(pred + ["verdict"], {"accepted": "yes", "problem": "sort-bytes"}), "malformed"),
    ("verdict for another problem", change(pred + ["verdict"], {"accepted": True, "problem": "contains-one"}), "malformed"),
]
fail = 0
state, p, _, _ = verify.decide([good()], PR, FILES, same)
print(("ok  " if state == "accepted" else "FAIL") + f" an honest result: {state}")
fail |= state != "accepted"
state, _, _, why = verify.decide([], PR, FILES, same)
print(("ok  " if state == "missing" else "FAIL") + " no result yet: waits")
fail |= state != "missing"
r = good(); r["verificationResult"]["statement"]["predicate"]["verdict"]["accepted"] = False
state, _, _, _ = verify.decide([r], PR, FILES, same)
print(("ok  " if state == "rejected" else "FAIL") + " a rejected verdict is passed on as a rejection")
fail |= state != "rejected"
# An old checker version, signed by itself: refused because the checker changed on main.
r = change(cert + ["buildSignerDigest"], "3" * 40); r["verificationResult"]["statement"]["predicate"]["checkerCommit"] = "3" * 40
for results, want in [([r], "old"), ([r, good()], "accepted"), ([cases[1][1], r], "old")]:
    state, p, _, _ = verify.decide(results, PR, FILES, same)
    print(("ok  " if state == want else "FAIL") + f" an out-of-date checker: {state}")
    fail |= state != want
for name, result, want in cases:
    state, _, _, why = verify.decide([result], PR, FILES, same)
    ok = state == "invalid" and want in why
    print(("ok  " if ok else "FAIL") + f" {name}: {why[:100]}")
    fail |= not ok
# A forged result next to an honest one does not hide the honest one, and never wins.
state, p, _, _ = verify.decide([cases[1][1], good()], PR, FILES, same)
print(("ok  " if state == "accepted" and p["verdict"]["bound"] == "9" else "FAIL") + " a forged result beside an honest one")
fail |= not (state == "accepted" and p["verdict"]["bound"] == "9")
# GitHub's part is asked of gh with every flag that matters.
src = open(verify.__file__).read()
for flag in ["--cert-identity\", SIGNER_URI", "--source-digest", "--deny-self-hosted-runners", "--predicate-type", "--repo"]:
    ok = flag in src
    print(("ok  " if ok else "FAIL") + f" gh attestation verify is called with {flag}")
    fail |= not ok
sys.exit(fail)
