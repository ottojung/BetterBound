"""Write the statement that the check workflow signs (check.yml, last job).

    predicate.py VERDICT.json SUBMISSION.lean EXPORT.json OUT.json

Every field comes from this job's own work or from GitHub's context, never from
the job that compiled the submission. Better Bound's recording job reads this
statement back from the attestation, after checking GitHub's signature on it
(scripts/ci/verify.py).
"""

import hashlib
import json
import os
import subprocess
import sys

TYPE = "https://ottojung.github.io/BetterBound/attestations/check/v1"


def sha256(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def main():
    verdict_path, source, export, out = sys.argv[1:5]
    E = os.environ
    verdict = json.load(open(verdict_path))
    manifest = json.load(open("lake-manifest.json"))
    statement = {
        "problem": E["PROBLEM"], "id": E["ID"], "path": E["PATH_IN_REPO"],
        "submissionSha256": sha256(source),
        "exportSha256": sha256(export),
        "checkerCommit": E["CHECKER_SHA"],
        "lean": subprocess.run(["lean", "--version"], capture_output=True, text=True).stdout.splitlines()[0],
        "mathlib": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
        "sourceRepository": E["GITHUB_REPOSITORY"], "sourceCommit": E["GITHUB_SHA"],
        "run": f"{E['GITHUB_SERVER_URL']}/{E['GITHUB_REPOSITORY']}/actions/runs/{E['GITHUB_RUN_ID']}",
        "verdict": verdict,
    }
    with open(out, "w") as f:
        json.dump(statement, f)
    v = {k: x for k, x in verdict.items() if k != "r5rs"}
    print(json.dumps(v))
    with open(E["GITHUB_STEP_SUMMARY"], "a") as f:
        word = "Accepted" if verdict["accepted"] else "Rejected"
        f.write(f"## {word}\n\n{verdict['reason']}\n\n")
        if verdict["accepted"]:
            f.write(f"Bound: {verdict['num']}/{verdict['den']}. Checked by: {', '.join(verdict['checkers'])}.\n\n"
                    "This result is signed. Open a pull request to Better Bound with this commit to record it.\n")


if __name__ == "__main__":
    main()
