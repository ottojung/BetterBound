"""Static checks on the check workflow that signs results (check.yml) and on the
Submit workflow that calls it. They guard the properties verify.py relies on.

    python3 scripts/test-check-workflow.py
"""

import sys

import yaml

check = yaml.safe_load(open(".github/workflows/check.yml"))
submit = yaml.safe_load(open(".github/workflows/submit.yml"))
jobs = check["jobs"]
fail = 0


def want(ok, what):
    global fail
    print(("ok   " if ok else "FAIL ") + what)
    fail |= not ok


on = check.get(True, check.get("on"))
want(list(on) == ["workflow_call"] and not on["workflow_call"], "it takes no inputs or secrets from the caller")
want(check.get("permissions") == {}, "no permissions unless a job asks")
want(set(jobs) == {"identify", "compile", "check"}, "three jobs: identify, compile, check")
want("id-token" not in jobs["compile"]["permissions"] and "attestations" not in jobs["compile"]["permissions"]
     and jobs["compile"]["permissions"] == {"contents": "read"},
     "the job that runs submission code can only read: it cannot get a signing token")
want(jobs["check"]["needs"] == ["identify", "compile"], "signing runs on its own machine, after the compile")
for name, job in jobs.items():
    want(job["runs-on"] == "ubuntu-latest", f"{name} runs on GitHub's machines")
    for step in job["steps"]:
        uses = step.get("uses", "")
        want(not uses.startswith("actions/cache"), f"{name} uses no cache the caller could fill")
        if uses.startswith("actions/checkout"):
            w = step.get("with", {})
            want(w.get("persist-credentials") is False, f"{name}: checkout keeps no token")
            if w.get("repository"):
                want(w["repository"] == "ottojung/BetterBound" and w["ref"] == "${{ needs.identify.outputs.sha }}",
                     f"{name}: Better Bound's code at the signed commit")
sign = [s for s in jobs["check"]["steps"] if s.get("uses", "").startswith("actions/attest")]
want(len(sign) == 1 and sign[0]["with"]["subject-path"] == "signed/Submission.lean",
     "it signs the submission file that the signing job copied itself")
run = " ".join(s.get("run", "") for s in jobs["check"]["steps"])
want("lean -o" not in run and "lake env lean " not in run, "the signing job never compiles submission code")
idrun = jobs["identify"]["steps"][-1]["run"]
want("job_workflow_sha" in idrun and "ottojung/BetterBound/.github/workflows/check.yml@" in idrun,
     "the commit comes from GitHub's signed token")
want(submit["jobs"]["check"]["uses"] == "ottojung/BetterBound/.github/workflows/check.yml@main",
     "the Submit workflow calls Better Bound's copy, not the fork's own")
sys.exit(fail)
