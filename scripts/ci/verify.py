"""Check the signed result of a submission before it is recorded.

The slow work, compiling and checking, runs in the submitter's own copy of the
repository, in Better Bound's check workflow (check.yml), which signs a
statement with GitHub's attestations. This script, in the recording workflow on
ottojung/BetterBound, accepts a result only if all of these hold:

- GitHub's signature is valid (`gh attestation verify`), the signer is
  ottojung/BetterBound/.github/workflows/check.yml on main, it ran on a machine of
  GitHub's own, and it ran on the exact commit that the pull request proposes,
  in the repository that the pull request comes from;
- that repository belongs to the account that opened the pull request (by
  GitHub's numeric ids), so a result cannot be borrowed from someone else's copy;
- the signed file is byte for byte the file in the pull request, at the same
  path, for the same problem and id;
- the signing workflow's commit is the one the statement names, and at that
  commit the checker, the problems and the Lean and Mathlib versions are exactly
  as they are on main now.

Only the certificate's fields come from GitHub; the statement was written by the
check workflow, which is trusted because the certificate names it as the signer.

    verify.py      (with the pull request's facts in the environment)

Sets the outputs state (accepted, rejected, missing or invalid), reason, and for
a verdict: verdict (base64), lean, mathlib, export_sha256, export_run, checked_by.
"""

import base64
import hashlib
import json
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(__file__))
import github  # noqa: E402

SIGNER = "ottojung/BetterBound/.github/workflows/check.yml"
# The signer exactly: that file as it is on Better Bound's own main branch. The same
# file name at any other branch, tag, pull request or commit is not the check.
SIGNER_URI = f"https://github.com/{SIGNER}@refs/heads/main"
TYPE = "https://ottojung.github.io/BetterBound/attestations/check/v1"
# What decides a verdict. A result signed by a commit where any of these differs
# from main is out of date.
CHECKER_PATHS = ["BetterBound", "BetterBound.lean", "Tools", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
                 ".github/workflows/check.yml", "scripts/ci/predicate.py"]


class Bad(Exception):
    pass


def judge(result, pr, digest, same_checker):
    """Check one verified attestation against the pull request. Returns the
    statement, or raises Bad with the reason."""
    cert = result["verificationResult"]["signature"]["certificate"]
    st = result["verificationResult"]["statement"]
    p = st.get("predicate") or {}
    if st.get("predicateType") != TYPE:
        raise Bad("it is not a Better Bound check result")
    if cert.get("buildSignerURI") != SIGNER_URI:
        raise Bad("it was not signed by the check workflow on Better Bound's main branch")
    if cert.get("runnerEnvironment") != "github-hosted":
        raise Bad("it was not made on one of GitHub's own machines")
    if cert.get("sourceRepositoryURI") != f"https://github.com/{pr['head_repo']}" \
            or str(cert.get("sourceRepositoryIdentifier")) != str(pr["head_repo_id"]):
        raise Bad("it was made in another repository than this pull request's")
    if str(cert.get("sourceRepositoryOwnerIdentifier")) != str(pr["author_id"]):
        raise Bad("it was made in a repository that does not belong to the account "
                  "that opened this pull request")
    if cert.get("sourceRepositoryDigest") != pr["head_sha"]:
        raise Bad("it was made for another commit than this pull request's latest one")
    if [s.get("digest", {}).get("sha256") for s in st.get("subject", [])] != [digest] \
            or p.get("submissionSha256") != digest:
        raise Bad("it is about another file than the one in this pull request")
    if (p.get("problem"), p.get("id"), p.get("path")) != (pr["problem"], pr["id"], pr["path"]):
        raise Bad("it is about another problem, id or path than this pull request's")
    signer = cert.get("buildSignerDigest")
    if p.get("checkerCommit") != signer:
        raise Bad("its statement names another checker than the one that signed it")
    if not same_checker(signer):
        raise Bad("it was checked by an older version of the checker or the problems; "
                  "run the check in your copy again (push any change), then push here")
    v = p.get("verdict") or {}
    if v.get("problem") != pr["problem"] or not isinstance(v.get("accepted"), bool):
        raise Bad("its verdict is malformed")
    return p


def same_checker_as_main(main_dir):
    def same(commit):
        if subprocess.run(["git", "-C", main_dir, "fetch", "-q", "--depth=1", "origin", commit],
                          capture_output=True).returncode != 0:
            return False
        for path in CHECKER_PATHS:
            a = subprocess.run(["git", "-C", main_dir, "rev-parse", f"{commit}:{path}"],
                               capture_output=True, text=True)
            b = subprocess.run(["git", "-C", main_dir, "rev-parse", f"HEAD:{path}"],
                               capture_output=True, text=True)
            if a.returncode != 0 or b.returncode != 0 or a.stdout != b.stdout:
                return False
        return True
    return same


def attestations(file, head_repo, head_sha):
    """Results that pass GitHub's own checks, newest first, or None if there are none."""
    out = subprocess.run(["gh", "attestation", "verify", file, "--repo", head_repo,
                          "--cert-identity", SIGNER_URI, "--source-digest", head_sha,
                          "--deny-self-hosted-runners", "--predicate-type", TYPE,
                          "--format", "json"], capture_output=True, text=True)
    if out.returncode != 0:
        print(out.stderr[-2000:], file=sys.stderr)
        return None
    results = json.loads(out.stdout)
    stamp = lambda r: max((t.get("timestamp", "") for t in r["verificationResult"].get("verifiedTimestamps", [])),
                          default="")
    return sorted(results, key=stamp, reverse=True)


def decide(results, pr, digest, same_checker):
    """The newest result that fits, or the state and reason when none does."""
    if not results:
        return "missing", None, ("No signed check result was found for this pull request's latest "
                                 "commit yet. The check runs in your own copy of the repository, on "
                                 "your account. If GitHub has turned Actions off there, which it does "
                                 "for new forks, turn them on in its Actions tab and push the commit "
                                 "again. If your copy has no Submit workflow, sync it with Better "
                                 "Bound's main first. If its Submit run failed, open it to see why. "
                                 "Once the run has finished, this pull request is looked at again "
                                 "automatically within about 15 minutes; there is nothing else to do.")
    reasons = []
    for r in results:
        try:
            p = judge(r, pr, digest, same_checker)
            return ("accepted" if p["verdict"]["accepted"] else "rejected"), p, ""
        except Bad as e:
            reasons.append(str(e))
    return "invalid", None, "The signed check result cannot be used: " + reasons[0] + "."


def main():
    E = os.environ
    file = os.path.abspath("submission")
    with open(file, "wb") as f:
        f.write(github.raw_file(E["HEAD_REPO"], E["PATH_IN_PR"], E["HEAD_SHA"]))
    digest = hashlib.sha256(open(file, "rb").read()).hexdigest()
    pr = {"head_repo": E["HEAD_REPO"], "head_repo_id": E["HEAD_REPO_ID"], "head_sha": E["HEAD_SHA"],
          "author_id": E["AUTHOR_ID"], "problem": E["PROBLEM"], "id": E["ID"], "path": E["PATH_IN_PR"]}
    results = attestations(file, pr["head_repo"], pr["head_sha"])
    state, p, reason = decide(results, pr, digest, same_checker_as_main(E.get("MAIN_DIR", ".")))
    github.set_output("state", state)
    github.set_output("reason", reason)
    print(state, reason)
    if p:
        github.set_output("verdict", base64.b64encode(json.dumps(p["verdict"]).encode()).decode())
        for k, name in [("lean", "lean"), ("mathlib", "mathlib"), ("export_sha256", "exportSha256"),
                        ("export_run", "run"), ("checked_by", "checkerCommit")]:
            github.set_output(k, p[name])


if __name__ == "__main__":
    main()
