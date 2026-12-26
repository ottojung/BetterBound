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
- the signed files are byte for byte the program and the proof in the pull request, for
  the same problem and id;
- the signing workflow's commit is the one the statement names, and at that
  commit the checker, the problems and the Lean and Mathlib versions are exactly
  as they are on main now.

Only the certificate's fields come from GitHub; the statement was written by the
check workflow, which is trusted because the certificate names it as the signer.

scripts/ci/submissions.py calls it for each pull request it looks at.
"""

import hashlib
import json
import re
import subprocess
import sys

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


class Old(Bad):
    """A good result from before the checker or the problems changed."""


def digests(files):
    """The SHA-256 of each file, by its name."""
    return {name: hashlib.sha256(content).hexdigest() for name, content in files.items()}


def judge(result, pr, files, same_checker):
    """Check one verified attestation against the pull request, whose files have the digests
    `files`. Returns the statement, or raises Bad with the reason."""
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
    # This also keeps out forks that an organization owns. An organization can have hosted
    # machines with an image of its own making, and such a machine could sign anything.
    if str(cert.get("sourceRepositoryOwnerIdentifier")) != str(pr["author_id"]):
        raise Bad("it was made in a repository that does not belong to the account "
                  "that opened this pull request")
    if cert.get("sourceRepositoryDigest") != pr["head_sha"]:
        raise Bad("it was made for another commit than this pull request's latest one")
    signed = [(s.get("name"), s.get("digest", {}).get("sha256")) for s in st.get("subject", [])]
    if sorted(signed) != sorted(files.items()) or p.get("files") != files:
        raise Bad("it is about other files than the ones in this pull request")
    if (p.get("problem"), p.get("id")) != (pr["problem"], pr["id"]):
        raise Bad("it is about another problem or id than this pull request's")
    signer = cert.get("buildSignerDigest")
    if p.get("checkerCommit") != signer:
        raise Bad("its statement names another checker than the one that signed it")
    if not same_checker(signer):
        raise Old("it was checked by an older version of the checker or the problems")
    v = p.get("verdict") or {}
    if v.get("problem") != pr["problem"] or not isinstance(v.get("accepted"), bool):
        raise Bad("its verdict is malformed")
    return p


def same_checker_as_main(main_dir):
    def same(commit):
        # The commit is one of main's, since check.yml there signed it, so this only fails
        # when GitHub does.
        subprocess.run(["git", "-C", main_dir, "fetch", "-q", "--depth=1", "origin", commit],
                       capture_output=True, timeout=60, check=True)
        for path in CHECKER_PATHS:
            a = subprocess.run(["git", "-C", main_dir, "rev-parse", f"{commit}:{path}"],
                               capture_output=True, text=True)
            b = subprocess.run(["git", "-C", main_dir, "rev-parse", f"HEAD:{path}"],
                               capture_output=True, text=True)
            if a.returncode != 0 or b.returncode != 0 or a.stdout != b.stdout:
                return False
        return True
    return same


def signed_at(result):
    return max((t.get("timestamp", "") for t in result["verificationResult"].get("verifiedTimestamps", [])),
               default="")


# What gh says when there is no result, or none that check.yml on main has signed. A
# repository's name can be part of the message, but it has no spaces.
NONE = "no attestations found|HTTP 404|no matching CertificateIdentity|(Policy|Sigstore) verification failed"


def run_number(statement):
    """The number of the run that made a statement."""
    return int(re.fullmatch(r"https://github\.com/[^/]+/[^/]+/actions/runs/([0-9]+)", statement["run"]).group(1))


def attestations(file, head_repo, head_sha):
    """Results about a file that pass GitHub's own checks, oldest first, or None if there are none."""
    try:
        out = subprocess.run(["gh", "attestation", "verify", file, "--repo", head_repo,
                              "--cert-identity", SIGNER_URI, "--source-digest", head_sha,
                              "--deny-self-hosted-runners", "--predicate-type", TYPE,
                              "--limit", "100", "--format", "json"], capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired:
        raise RuntimeError("gh attestation verify took too long") from None
    if out.returncode != 0:
        print(out.stderr[-2000:], file=sys.stderr)
        # Anything else that went wrong does not mean that there is no result.
        if not re.search(NONE, out.stderr, re.I):
            raise RuntimeError("the signed results could not be read")
        return None
    return sorted(json.loads(out.stdout), key=signed_at)


def signature(results, statement):
    """The signed bundle that holds a statement, as `gh attestation verify --bundle` reads it.
    None if gh leaves it out: a record is not lost over that."""
    return next((r.get("attestation") or {}).get("bundle") for r in results
                if r["verificationResult"]["statement"].get("predicate") is statement)


def decide(results, pr, files, same_checker):
    """(state, statement, when it was signed, reason) for the first accepted result that
    fits, or else the last rejected one, or the state and the reason when none fits. The
    states are accepted, rejected, old, missing and invalid. `old` means that the submission
    has to be checked once more, because the checker changed."""
    if not results:
        return "missing", None, "", ""
    reasons, rejected, old = [], None, None
    for r in results:
        try:
            p = judge(r, pr, files, same_checker)
            if p["verdict"]["accepted"]:
                return "accepted", p, signed_at(r), ""
            rejected = "rejected", p, signed_at(r), ""
        except Old:
            old = "old", None, "", ""
        except Bad as e:
            reasons.insert(0, str(e))
    return rejected or old or ("invalid", None, "", "The signed check result cannot be used: " + reasons[0] + ".")
