"""Take in submission pull requests: look for each one's signed check result, record the
accepted ones and close every pull request that is decided.

    submissions.py look     goes through the open pull requests, answers those that are
                            turned down or cannot be used, and notes the accepted ones
    submissions.py record   puts the accepted ones on the boards
    submissions.py finish   writes queue.json for the website, and rebuilds the website
                            if anything on the data branch changed

The Submissions workflow runs all three every few minutes, from main. Nothing that a
stranger does starts it, and no pull request can make it do more than a fixed amount of
work in one go (config/submissions.json):

- it asks for the open pull requests in one request per hundred, the oldest and the newest
  first, so that a pile of them has two ends to hide behind and covers neither;
- it looks at `looksPerSweep` of them. Half of those looks go to pull requests that it has
  not looked at yet, one from each account before a second from any. The other half go to
  those that wait, in random order. It stops looking after ten minutes;
- before a result takes a record, it looks at the older pull requests for that problem, so
  that a copy cannot overtake the original;
- a file has at most `maxFileBytes` bytes;
- an account has at most `openPerAccount` submissions open. A submission that lowers the
  record by a hundredth or more is always recorded. Of all others, an account gets
  `perAccountPerDay` a day and all accounts together get `othersPerDay`;
- every pull request ends: it is recorded, answered and closed, or closed after
  `waitDays` days without a check result.

A submission pull request adds exactly one file, submissions/<problem>/<id>/Submission.lean,
or Submission.scm for a program without a proof, and changes nothing else. A pull request
that touches nothing under submissions/ is none of this script's business.
"""

import datetime
import fractions
import hashlib
import json
import os
import random
import re
import sys
import tempfile
import time
import traceback
import urllib.error

sys.path.insert(0, os.path.dirname(__file__))
import databranch as data  # noqa: E402
import github  # noqa: E402
import record  # noqa: E402
import verify  # noqa: E402

E = os.environ
PATTERN = re.compile(r"submissions/([a-z0-9][a-z0-9-]{0,39})/([a-z0-9][a-z0-9-]{0,39})/Submission\.(lean|scm)")
LABEL = "waiting"
STATE = os.path.join(E.get("RUNNER_TEMP", tempfile.gettempdir()), "sweep.json")
# How many entries of the queue the website shows.
SHOWN = 100
# Requests to GitHub that one look or one answer takes at most, and how many to leave
# alone of the thousand an hour that the workflow has.
COST, SPARE = 5, 100
# How long one run looks, in seconds, and how many pages of pull requests it reads from
# each end.
LOOKING, PAGES = 600, 10

QUERY = """query($owner: String!, $name: String!, $after: String, $size: Int!, $from: OrderDirection!, $files: Boolean!) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: $size, after: $after, orderBy: {field: CREATED_AT, direction: $from}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number createdAt baseRefName headRefOid changedFiles
        author { login ... on User { databaseId } }
        headRepository { databaseId nameWithOwner }
        files(first: 2) @include(if: $files) { nodes { path changeType } }
        labels(first: 5) { nodes { name } }
      }
    }
  }
}"""


def config():
    return json.load(open(os.path.join(data.MAIN_DIR, "config", "submissions.json")))


def now():
    return datetime.datetime.now(datetime.timezone.utc)


def age(stamp):
    return now() - datetime.datetime.fromisoformat(stamp.replace("Z", "+00:00"))


def pages(repo, direction):
    """The open pull requests from one end, up to PAGES hundred of them, and whether that
    was all. When GitHub fails on a request, the rest is asked for in smaller pieces, and at
    last without the files, so that one monstrous pull request cannot hide the others."""
    owner, name = repo.split("/")
    ways = [(100, True), (20, True), (5, True), (5, False)]
    out, after, asked = [], None, 0
    while asked < 100 * PAGES:
        size, files = ways[0]
        answer = github.graphql(QUERY, owner=owner, name=name, after=after, size=size,
                                files=files, **{"from": direction})
        page = ((answer or {}).get("repository") or {}).get("pullRequests")
        if not page:
            ways.pop(0)
            if not ways:
                raise RuntimeError("GitHub does not list the pull requests")
            continue
        out += [p for p in page["nodes"] if p]
        asked += size
        after = page["pageInfo"]["endCursor"]
        if not files:  # past the one that did not work, try with the files again
            ways.insert(0, (5, True))
        if not page["pageInfo"]["hasNextPage"]:
            return out, True
    return out, False


def open_submissions(repo):
    """The open pull requests that touch submissions/, oldest first."""
    found, complete = pages(repo, "ASC")
    if not complete:
        print("::warning::There are too many open pull requests to read them all.")
        found += pages(repo, "DESC")[0]
    out = {}
    for p in found:
        files = [f for f in ((p.get("files") or {}).get("nodes") or []) if f]
        if not any(f["path"].startswith("submissions/") for f in files):
            continue
        m = PATTERN.fullmatch(files[0]["path"])
        author, head = p["author"] or {}, p["headRepository"] or {}
        out[p["number"]] = {
            "pr": p["number"], "openedAt": p["createdAt"], "head_sha": p["headRefOid"],
            "author": author.get("login"), "author_id": author.get("databaseId"),
            "head_repo": head.get("nameWithOwner"), "head_repo_id": head.get("databaseId"),
            "path": files[0]["path"], "problem": m and m.group(1), "id": m and m.group(2),
            "waited": any(l["name"] == LABEL for l in p["labels"]["nodes"]),
            "bad": malformed(p, files, m)}
    return [out[n] for n in sorted(out)]


def malformed(p, files, m):
    """Why this pull request cannot be a submission, or None."""
    if p["changedFiles"] != 1:
        return ("A submission adds exactly one file, submissions/<problem>/<id>/Submission.lean "
                f"(or Submission.scm), and nothing else. This pull request changes {p['changedFiles']} files.")
    if not m:
        return ("The file is not at submissions/<problem>/<id>/Submission.lean (or Submission.scm), "
                "where <problem> and <id> use lowercase letters, digits and dashes.")
    if files[0]["changeType"] != "ADDED":
        return "A submission adds a new file. It does not change an existing one."
    if p["baseRefName"] != "main":
        return "A submission is a pull request against the branch main."
    if not p["author"] or not p["author"].get("databaseId") or not p["headRepository"]:
        return "The account or the fork behind this pull request no longer exists."
    if not any(q["id"] == m.group(1) for q in data.problems()):
        return f"There is no problem called {m.group(1)}."
    return None


def is_owner(repo, sub):
    return (sub["author"] or "").lower() == repo.split("/")[0].lower()


def in_turns(subs):
    """The order to look in. New ones and ones that wait take turns. Among the new ones,
    every account's first one comes before any account's second one. Those that wait come in
    random order."""
    seen, turn = {}, {}
    for s in subs:
        turn[s["pr"]] = seen[s["author_id"]] = seen.get(s["author_id"], -1) + 1
    new = sorted((s for s in subs if not s["waited"]), key=lambda s: (turn[s["pr"]], s["pr"]))
    old = [s for s in subs if s["waited"]]
    random.shuffle(old)
    pairs = [x for pair in zip(new, old) for x in pair]
    n = len(pairs) // 2
    return pairs + new[n:] + old[n:]


def ledgers():
    for p in data.problems():
        path = data.path("problems", p["id"], "ledger.json")
        if os.path.exists(path):
            yield json.load(open(path))


def lowers(record, bound):
    """Whether a bound lowers a record by a hundredth or more."""
    return bound <= record * fractions.Fraction(99, 100)


def recorded_today():
    """How many submissions each account had recorded in the last day, and how many all
    accounts had, leaving out those that lowered a record by a hundredth or more."""
    accounts, total = {}, 0
    for led in ledgers():
        for s in led["submissions"]:
            if age(s["recordedAt"]) < datetime.timedelta(days=1) \
                    and not lowers(fractions.Fraction(s["recordBefore"]), fractions.Fraction(s["bound"])):
                accounts[s["accountId"]] = accounts.get(s["accountId"], 0) + 1
                total += 1
    return accounts, total


def record_of(problem):
    """A problem's record as it is now."""
    path = data.path("problems", problem, "ledger.json")
    if os.path.exists(path):
        return fractions.Fraction(json.load(open(path))["record"])
    return fractions.Fraction(next(p["initialRecord"] for p in data.problems() if p["id"] == problem))


def bound(sub):
    v = sub["statement"]["verdict"]
    return fractions.Fraction(v["num"], v["den"])


def comment(repo, sub, body):
    github.call("POST", f"/repos/{repo}/issues/{sub['pr']}/comments", {"body": body[:60000]})


def close(repo, sub, body):
    # Closing comes first. A pull request can be in a state where nobody can comment on it.
    github.call("PATCH", f"/repos/{repo}/pulls/{sub['pr']}", {"state": "closed"})
    try:
        comment(repo, sub, body)
    except urllib.error.HTTPError as err:
        print(f"could not comment on #{sub['pr']}: {err.code}", file=sys.stderr)


AGAIN = "\n\nThis pull request is closed. Open a new one when you want to try again."


def wait(repo, sub, body):
    """Say once why a pull request waits. The label remembers that it was said."""
    if not sub["waited"]:
        comment(repo, sub, body)
        github.call("POST", f"/repos/{repo}/issues/{sub['pr']}/labels", {"labels": [LABEL]})


def rejection(v):
    """What a turned down submission is told."""
    # The reason can quote names from the submission, so it goes in a code block, where a
    # name like @someone does not notify anyone.
    text = v["reason"][:3000]
    used = ""
    if v["budget"]:  # 0 when a program was turned away before there was a proof to check
        text += ("\n\nAxioms used: " + (", ".join(v["axioms"]) or "none"))[:1000]
        used = f"\n\nProof checking used {v['heartbeats']} of the budget of {v['budget']} thousand kernel heartbeats."
    return "Turned down:\n\n~~~\n" + text.replace("~~~", "~ ~ ~") + "\n~~~" + used


def look_at(repo, sub, cfg, same_checker):
    """Look for one submission's signed result. Returns what it waits for, or None once
    it is decided; an accepted one also gets its statement."""
    try:
        file = github.raw_file(sub["head_repo"], sub["path"], sub["head_sha"], limit=cfg["maxFileBytes"])
    except github.TooLarge:
        close(repo, sub, f"The file is larger than {cfg['maxFileBytes']:,} bytes, the most a submission can have." + AGAIN)
        return None
    except urllib.error.HTTPError as err:
        if err.code != 404:
            raise
        close(repo, sub, "The file could not be read from your fork." + AGAIN)
        return None
    digest = hashlib.sha256(file).hexdigest()
    with tempfile.NamedTemporaryFile() as f:
        f.write(file)
        f.flush()
        results = verify.attestations(f.name, sub["head_repo"], sub["head_sha"])
    state, statement, signed_at, reason = verify.decide(results, sub, digest, same_checker)
    if state == "missing":
        if age(sub["openedAt"]) > datetime.timedelta(days=cfg["waitDays"]):
            close(repo, sub, f"No signed check result came in {cfg['waitDays']} days." + AGAIN)
            return None
        wait(repo, sub, reason)
        return "their check"
    if state == "invalid":
        close(repo, sub, reason + AGAIN)
    elif state == "rejected":
        close(repo, sub, rejection(statement["verdict"]) + AGAIN)
    else:
        sub.update(statement=statement, signedAt=signed_at)
        return "its turn"
    return None


def look():
    """Decide what can be decided now, and write down the rest for `record` and `finish`."""
    repo, cfg = E["REPO"], config()
    subs = open_submissions(repo)
    state = {"paused": bool(cfg["paused"]), "accepted": [], "waiting": [], "errors": 0}
    if cfg["paused"]:
        state["waiting"] = [{**s, "for": "pause"} for s in subs]
        return save(state)
    data.fetch()
    room = min(cfg["looksPerSweep"], max(0, github.requests_left() - SPARE) // COST)
    until = time.monotonic() + LOOKING
    mine, same_checker = {}, verify.same_checker_as_main(data.MAIN_DIR)
    for s in subs:
        n = mine[s["author_id"]] = mine.get(s["author_id"], 0) + 1
        s["over"] = n > cfg["openPerAccount"] and not is_owner(repo, s)
    queue, extra = in_turns(subs), cfg["looksPerSweep"]
    while queue:
        s = queue.pop(0)
        if "for" in s:
            continue
        s["for"] = "its turn"
        if room <= 0 or time.monotonic() > until:
            state["waiting"].append(s)
            continue
        room -= 1
        try:
            if s["bad"]:
                close(repo, s, s["bad"] + AGAIN)
            elif s["over"]:
                close(repo, s, f"An account can have {cfg['openPerAccount']} submissions open at a time." + AGAIN)
            else:
                s["for"] = look_at(repo, s, cfg, same_checker)
                if s["for"]:
                    state["accepted" if s.get("statement") else "waiting"].append(s)
                if s.get("statement") and bound(s) < record_of(s["problem"]):
                    older = [o for o in subs if "for" not in o and o["problem"] == s["problem"] and o["pr"] < s["pr"]
                             and o["author_id"] != s["author_id"] and not o["bad"] and not o["over"]][:extra]
                    queue, room, extra = older + queue, room + len(older), extra - len(older)
        except github.Busy:  # GitHub wants us to stop for now
            room = 0
            state["waiting"].append(s)
        except Exception:  # one pull request never stops the others, and goes behind them
            traceback.print_exc()
            state["errors"] += 1
            state["waiting"].append(s)
            put_behind(repo, s, cfg)
    # The first to have a signed result goes first, whoever opened a pull request first.
    state["accepted"].sort(key=lambda s: (s["signedAt"], s["pr"]))
    github.set_output("accepted", "true" if state["accepted"] else "false")
    save(state)


def put_behind(repo, sub, cfg):
    """After an error: the label puts a pull request among those that wait, and one that
    fails for days is closed."""
    try:
        if age(sub["openedAt"]) > datetime.timedelta(days=cfg["waitDays"]):
            close(repo, sub, "Better Bound could not read this submission." + AGAIN)
        elif not sub["waited"]:
            github.call("POST", f"/repos/{repo}/issues/{sub['pr']}/labels", {"labels": [LABEL]})
    except Exception:
        traceback.print_exc()


def record_all():
    """Record the accepted ones, in order, within the limits."""
    repo, cfg, state = E["REPO"], config(), load()
    accepted, state["accepted"] = state["accepted"], []
    while accepted:
        s = accepted.pop(0)
        try:
            data.fetch()
            accounts, total = recorded_today()
            if not lowers(record_of(s["problem"]), bound(s)) and not record.done(s) \
                    and (accounts.get(s["author_id"], 0) >= cfg["perAccountPerDay"] or total >= cfg["othersPerDay"]) \
                    and not is_owner(repo, s):
                s["for"] = "daily limit"
                state["waiting"].append(s)
                wait(repo, s, "This submission is accepted. Better Bound has recorded as many as it takes in a day, "
                     "so this one waits. It is recorded by itself, and there is nothing you have to do.")
                continue
            source = github.raw_file(s["head_repo"], s["path"], s["head_sha"], limit=cfg["maxFileBytes"])
            said = record.record(repo, s, source)
            state["changed"] = True
            close(repo, s, said)
        except github.Busy:
            state["waiting"] += [s, *accepted]
            accepted = []
        except Exception:
            traceback.print_exc()
            state["errors"] += 1
            state["waiting"].append(s)
            put_behind(repo, s, cfg)
        save({**state, "accepted": accepted})


def finish():
    """Write the queue for the website, and rebuild the website if the data changed."""
    state = load()
    waiting = sorted(state["waiting"] + state["accepted"], key=lambda s: s["pr"])
    status = {"paused": state["paused"], "count": len(waiting), "waiting": [
        {"pr": s["pr"], "account": s["author"], "openedAt": s["openedAt"], "problem": s["problem"],
         "id": s["id"], "waitingFor": s["for"]} for s in waiting[:SHOWN]]}
    stamp = now().strftime("%Y-%m-%dT%H:%M:%SZ")

    def change():
        data.build_index()  # main may have a new problem since the last record
        p = data.path("queue.json")
        old = json.load(open(p)) if os.path.exists(p) else {}
        if {k: v for k, v in old.items() if k != "changedAt"} != status:
            with open(p, "w") as f:
                json.dump({**status, "changedAt": stamp}, f, indent=2)
                f.write("\n")
        return True

    _, sha = data.commit_and_push(change, "Update the submission queue")
    if sha or state.get("changed"):
        github.call("POST", f"/repos/{E['REPO']}/actions/workflows/pages.yml/dispatches", {"ref": "main"})
    if state["errors"]:
        sys.exit(f"{state['errors']} pull requests could not be handled. They are tried again next time.")


def save(state):
    with open(STATE, "w") as f:
        json.dump(state, f)


def load():
    return json.load(open(STATE))


if __name__ == "__main__":
    {"look": look, "record": record_all, "finish": finish}[sys.argv[1]]()
