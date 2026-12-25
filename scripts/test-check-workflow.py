"""Static checks on the check workflow that signs results (check.yml) and on the
Submit workflow that calls it. They guard the properties verify.py relies on.

    python3 scripts/test-check-workflow.py
"""

import sys

import yaml

check = yaml.safe_load(open(".github/workflows/check.yml"))
received = yaml.safe_load(open(".github/workflows/submission-received.yml"))
record = yaml.safe_load(open(".github/workflows/submission.yml"))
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
want(jobs["compile"]["if"] == "needs.identify.outputs.kind == 'proof'"
     and "needs.compile.result == 'success' || needs.identify.outputs.kind == 'program'" in jobs["check"]["if"]
     and "needs.identify.result == 'success'" in jobs["check"]["if"],
     "only a program without Lean code skips the compile")
want([s["name"] for s in jobs["check"]["steps"] if "if" in s] == [
    "Run a program without a proof on every input", "Build the trusted library and checker",
    "Fetch the compiled text", "Check with both kernels"]
     and all(s["if"] == "steps.prove.outputs.refused != 'yes'" for s in jobs["check"]["steps"]
             if s.get("name") in ("Build the trusted library and checker", "Check with both kernels")),
     "both kernels are skipped only for a program that is already turned down")
for name, job in jobs.items():
    want(job["runs-on"] == "ubuntu-latest", f"{name} runs on GitHub's machines")
    for step in job["steps"]:
        uses = step.get("uses", "")
        want(not uses.startswith("actions/cache"), f"{name} uses no cache the caller could fill")
        if uses.startswith("actions/checkout"):
            w = step.get("with", {})
            want(w.get("persist-credentials") is False, f"{name}: checkout keeps no token")
            if w.get("repository"):
                own = "steps.id" if name == "check" else "needs.identify"
                want(w["repository"] == "ottojung/BetterBound" and w["ref"] == "${{ %s.outputs.sha }}" % own,
                     f"{name}: Better Bound's code at the signed commit")
sign = [s for s in jobs["check"]["steps"] if s.get("uses", "").startswith("actions/attest")]
want(len(sign) == 1 and sign[0]["with"]["subject-path"] == "signed/submission",
     "it signs the submission file that the signing job copied itself")
last = jobs["check"]["steps"][-2:]
want(last[0] is sign[0] and last[1]["name"] == "Accepted or turned down",
     "a refusal is signed first, and then turns the run red")
run = " ".join(s.get("run", "") for s in jobs["check"]["steps"])
want("lean -o" not in run and "lake env lean " not in run, "the signing job never compiles submission code")
# Another job of the same run can be on a machine that the caller owns, so what it
# says is not trusted: the signing job works out the commit and the file by itself.
want("needs.identify" not in str(jobs["check"]["steps"]) and "needs.compile" not in str(jobs["check"]["steps"]),
     "the signing job takes no value from another job")
want([s.get("id") for s in jobs["check"]["steps"]][1] == "id"
     and jobs["check"]["steps"][:2] == jobs["identify"]["steps"],
     "the signing job identifies the submission first, in the same way")
idrun = jobs["identify"]["steps"][-1]["run"]
want("job_workflow_sha" in idrun and "ottojung/BetterBound/.github/workflows/check.yml@" in idrun,
     "the commit comes from GitHub's signed token")
want(submit["jobs"]["check"]["uses"] == "ottojung/BetterBound/.github/workflows/check.yml@main",
     "the Submit workflow calls Better Bound's copy, not the fork's own")

# The pull request side runs nothing of the submission's and holds no token.
ron = received.get(True, received.get("on"))
want(list(ron) == ["pull_request"], "the pull request workflow starts on pull_request, not pull_request_target")
want(received.get("permissions") == {}, "the pull request workflow has no permissions")
rsteps = [s for j in received["jobs"].values() for s in j["steps"]]
want(all("uses" not in s for s in rsteps) and all(s.get("run", "").startswith("echo ") for s in rsteps),
     "the pull request workflow checks out nothing and only prints a line")
# The recording side runs from main and never runs or checks out the pull request's code.
won = record.get(True, record.get("on"))
want(list(won) == ["workflow_run"] and won["workflow_run"]["workflows"] == ["Submission received"],
     "recording starts from the pull request workflow's run, as main's copy")
want(record.get("permissions") == {}, "recording has no permissions unless a job asks")
for name, job in record["jobs"].items():
    for step in job["steps"]:
        if step.get("uses", "").startswith("actions/checkout"):
            w = step.get("with", {})
            want("ref" not in w and "repository" not in w and w.get("persist-credentials") is False,
                 f"recording ({name}) checks out main only, and keeps no token")
        want("github.event.workflow_run.head_branch" not in str(step)
             and "pull_request.title" not in str(step), f"recording ({name}) uses no text the submitter chose")
want("attestations" in record["jobs"]["record"]["permissions"]
     and "id-token" not in record["jobs"]["record"]["permissions"],
     "recording can read signatures but cannot sign")
sys.exit(fail)
