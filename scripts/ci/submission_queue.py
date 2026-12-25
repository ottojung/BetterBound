"""The submission queue.

    submission_queue.py mark    from the Submission workflow, when a submission waits, for the
                     pause, the daily limit (QUEUE_KIND=turn) or the signed
                     check in its own copy (QUEUE_KIND=check): labels the pull
                     request `queued` and keeps one comment on it up to date with
                     the reason and the run to try again
    submission_queue.py leave   from the Submission workflow, when a submission is checked:
                     takes the label off
    submission_queue.py sweep   from the Submission queue workflow, every 15 minutes: tries
                     waiting submissions again, oldest first, at most
                     checksPerSweep of them, skipping those that would still wait,
                     and writes queue.json on the data branch for the website

A waiting submission is tried again by running its Submission workflow run once
more, which reads config/submissions.json from main as it is then and looks
for the signed check result again. Looking again is cheap, so submissions that
wait for their own check are looked at on every sweep and do not count against
checksPerSweep.
"""

import datetime
import json
import os
import re
import sys
import urllib.error

sys.path.insert(0, os.path.dirname(__file__))
import databranch as data  # noqa: E402
import github  # noqa: E402
import submission_pr  # noqa: E402

E = os.environ
LABEL = "queued"
MARK = re.compile(r"<!-- bb-queue run=(\d+)(?: kind=(\w+))? -->")


def comments(repo, pr):
    out = []
    for page in range(1, 6):
        got = github.call("GET", f"/repos/{repo}/issues/{pr}/comments?per_page=100&page={page}")
        out += got
        if len(got) < 100:
            break
    return out


def queue_comment(repo, pr):
    for c in comments(repo, pr):
        if c["user"]["login"] == "github-actions[bot]" and MARK.search(c["body"]):
            return c
    return None


def mark():
    repo, pr, run, why = E["REPO"], E["PR"], E["RUN_ID"], E["QUEUE_REASON"]
    kind = E.get("QUEUE_KIND", "turn")
    body = f"{why}\n\n<!-- bb-queue run={run} kind={kind} -->"
    old = queue_comment(repo, pr)
    if old is None:
        github.call("POST", f"/repos/{repo}/issues/{pr}/comments", {"body": body})
    elif old["body"] != body:
        github.call("PATCH", f"/repos/{repo}/issues/comments/{old['id']}", {"body": body})
    github.call("POST", f"/repos/{repo}/issues/{pr}/labels", {"labels": [LABEL]})


def leave():
    repo, pr = E["REPO"], E["PR"]
    try:
        github.call("DELETE", f"/repos/{repo}/issues/{pr}/labels/{LABEL}")
    except urllib.error.HTTPError as err:
        if err.code != 404:
            raise


def waiting(repo):
    """Open pull requests labelled `queued`, oldest first."""
    out = []
    for page in range(1, 11):
        got = github.call("GET", f"/repos/{repo}/issues?state=open&labels={LABEL}"
                          f"&sort=created&direction=asc&per_page=100&page={page}")
        out += [i for i in got if "pull_request" in i]
        if len(got) < 100:
            break
    return out


def sweep():
    repo = E["REPO"]
    cfg = github.config(repo)
    queue = []
    tried = 0
    for issue in waiting(repo):
        pr = github.call("GET", f"/repos/{repo}/pulls/{issue['number']}")
        files = github.call("GET", f"/repos/{repo}/pulls/{issue['number']}/files?per_page=5")
        m = submission_pr.PATTERN.fullmatch(files[0]["filename"]) if len(files) == 1 else None
        why = submission_pr.queue_reason(repo, pr)
        item = {"pr": pr["number"], "account": pr["user"]["login"], "openedAt": pr["created_at"],
                "problem": m.group(1) if m else None, "id": m.group(2) if m else None,
                "waitingFor": "pause" if cfg.get("paused") else "daily limit" if why else "its turn"}
        old = queue_comment(repo, pr["number"])
        found = MARK.search(old["body"]) if old else None
        run = found.group(1) if found else None
        if why is None and found and found.group(2) == "check":
            item["waitingFor"] = "their check"
        cheap = item["waitingFor"] == "their check"
        if why is None and run and (cheap or tried < int(cfg["checksPerSweep"])):
            state = github.call("GET", f"/repos/{repo}/actions/runs/{run}")
            if state["status"] == "completed":
                try:
                    github.call("POST", f"/repos/{repo}/actions/runs/{run}/rerun")
                    if not cheap:
                        tried += 1
                        item["waitingFor"] = "the checker"
                except urllib.error.HTTPError as err:
                    print(f"could not run #{pr['number']} again: {err.code}", file=sys.stderr)
                    github.call("POST", f"/repos/{repo}/issues/{pr['number']}/comments", {"body":
                        "This submission waited too long to be recorded from its old run. "
                        "Push any change to this pull request to have it looked at again."})
                    leave_pr(repo, pr["number"])
                    continue
            elif not cheap:
                item["waitingFor"] = "the checker"
        queue.append(item)
    status = {"paused": bool(cfg.get("paused")), "perAccountPerDay": int(cfg["perAccountPerDay"]),
              "waiting": queue}
    write_status(status)


def leave_pr(repo, pr):
    E["PR"] = str(pr)
    leave()


def write_status(status):
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    def change():
        p = data.path("queue.json")
        old = json.load(open(p)) if os.path.exists(p) else {}
        if {k: v for k, v in old.items() if k != "changedAt"} == status:
            return None
        with open(p, "w") as f:
            json.dump({**status, "changedAt": now}, f, indent=2)
            f.write("\n")
        return True

    changed, sha = data.commit_and_push(change, "Update the submission queue")
    if sha:
        github.call("POST", f"/repos/{E['REPO']}/actions/workflows/pages.yml/dispatches",
                    {"ref": "main"})


if __name__ == "__main__":
    {"mark": mark, "leave": leave, "sweep": sweep}[sys.argv[1]]()
