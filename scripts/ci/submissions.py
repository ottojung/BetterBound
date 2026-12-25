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
  first, so that a pile of them has two ends to hide behind and covers neither. It also asks
  for those that wait, and stops asking after a few minutes;
- it looks at `looksPerSweep` of them. Half of those looks go to pull requests that it has
  not looked at yet, one from each account before a second from any. The other half go to
  those that wait. Among equals the order is random, so nobody can stand in front. It stops
  looking after ten minutes;
- whoever started the check first goes first. A file is public once it is pushed, so before
  a result takes a record, the script looks at the other pull requests for that problem.
  If there are too many for one run, or a new one's check is still running, the result
  waits for up to an hour, and queue.json remembers it;
- a file has at most `maxFileBytes` bytes;
- an account has at most `openPerAccount` submissions open. A submission that lowers the
  record by a hundredth or more is always recorded. Of all others, an account gets
  `perAccountPerDay` a day. All accounts together get `othersPerDay` a day that do not beat
  the record;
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
LABEL, FULL = "waiting", "daily limit"
STATE = os.path.join(E.get("RUNNER_TEMP", tempfile.gettempdir()), "sweep.json")
# How many entries of the queue the website shows.
SHOWN = 100
# Requests to GitHub that one look or one answer takes at most, and how many to leave
# alone of the thousand an hour that the workflow has.
COST, SPARE = 6, 100
# How long one run looks, and how long it reads one list of pull requests, in seconds.
LOOKING, LISTING = 600, 120
# How many pages of pull requests it reads from each end.
PAGES = 10
# How long a result that takes a record can be kept waiting for the others, and how long
# the queue remembers it, which leaves a few runs to look at the first one again.
HOLD, REMEMBER = datetime.timedelta(hours=1), datetime.timedelta(hours=3)

LIST = """query($owner: String!, $name: String!, $after: String, $size: Int!, $from: OrderDirection!, $labels: [String!]) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, labels: $labels, first: $size, after: $after, orderBy: {field: CREATED_AT, direction: $from}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        id number createdAt baseRefName headRefOid changedFiles
        author { login ... on User { databaseId } }
        headRepository { databaseId nameWithOwner }
        labels(first: 5) { nodes { name } }
      }
    }
  }
}"""
FILES = """query($ids: [ID!]!) {
  nodes(ids: $ids) {
    ... on PullRequest {
      id files(first: 2) { nodes { path changeType } } commits(last: 1) { nodes { commit { committedDate } } }
    }
  }
}"""
# A pull request that changes more files than this is not taken for a submission that went
# wrong, and is left alone.
MOST_FILES = 100


def config():
    return json.load(open(os.path.join(data.MAIN_DIR, "config", "submissions.json")))


def now():
    return datetime.datetime.now(datetime.timezone.utc)


def age(stamp):
    return now() - datetime.datetime.fromisoformat(stamp.replace("Z", "+00:00"))


def pages(repo, direction, labels=None):
    """The open pull requests from one end, up to PAGES hundred of them, without their files,
    and whether that was all."""
    owner, name = repo.split("/")
    out, after, size = [], None, 100
    until = time.monotonic() + LISTING
    while len(out) < 100 * PAGES and time.monotonic() < until:
        answer = github.graphql(LIST, owner=owner, name=name, after=after, size=size,
                                labels=labels, **{"from": direction})
        page = ((answer or {}).get("repository") or {}).get("pullRequests")
        if not page:  # ask for fewer at a time
            if size == 1:
                break
            size //= 10
            continue
        size = min(100, 10 * size)
        # In an answer with an error, what is missing may only have failed. Leave it for later.
        out += [p for p in page["nodes"] if p and not (
            answer.get("failed") and None in (p["author"], p["headRepository"], p["labels"]))]
        after = page["pageInfo"]["endCursor"]
        if not page["pageInfo"]["hasNextPage"]:
            return out, True
    return out, False


def read_files(found):
    """The first two files of each pull request and the date of its last commit, by its id.
    When GitHub fails on some of them together, they are asked for in halves, so that one
    cannot hide the others."""
    ids = [p["id"] for p in found if p["changedFiles"] <= MOST_FILES]
    groups, out = [ids[i:i + 100] for i in range(0, len(ids), 100)], {}
    until = time.monotonic() + LISTING
    while groups and time.monotonic() < until:
        group = groups.pop(0)
        answer = github.graphql(FILES, ids=group)
        if answer is None and len(group) > 1:
            groups[:0] = [group[:len(group) // 2], group[len(group) // 2:]]
        for p in (answer or {}).get("nodes") or []:
            if p and p.get("files"):
                last = (p.get("commits") or {}).get("nodes") or [{}]
                out[p["id"]] = ([f for f in p["files"]["nodes"] or [] if f],
                                ((last[0] or {}).get("commit") or {}).get("committedDate"))
    if ids and not out:
        print("::warning::GitHub does not say which files the pull requests change.")
    return out


def pushed_at(p, committed):
    """When a pull request was last pushed to. A commit's date is whatever its author wrote,
    so it only counts when it is after the opening and not in the future."""
    try:
        if committed and datetime.timedelta(0) <= age(committed) < age(p["createdAt"]):
            return committed
    except ValueError:
        pass
    return p["createdAt"]


def open_submissions(repo):
    """The open pull requests that touch submissions/, oldest first."""
    found, complete = pages(repo, "ASC")
    if not complete:
        print("::warning::There are too many open pull requests to read them all.")
        found += pages(repo, "DESC")[0] + pages(repo, "ASC", [LABEL, FULL])[0]
        if not found:
            raise RuntimeError("GitHub does not list the pull requests")
        found = list({p["id"]: p for p in found}.values())
    file_lists = read_files(random.sample(found, len(found)))
    out = {}
    for p in found:
        files, committed = file_lists.get(p["id"], ([], None))
        if not any(f["path"].startswith("submissions/") for f in files):
            continue
        m = PATTERN.fullmatch(files[0]["path"])
        author, head = p["author"] or {}, p["headRepository"] or {}
        out[p["number"]] = {
            "pr": p["number"], "openedAt": p["createdAt"], "head_sha": p["headRefOid"],
            "author": author.get("login"), "author_id": author.get("databaseId"),
            "head_repo": head.get("nameWithOwner"), "head_repo_id": head.get("databaseId"),
            "path": files[0]["path"], "problem": m and m.group(1), "id": m and m.group(2),
            "pushedAt": pushed_at(p, committed),
            "labels": [l["name"] for l in p["labels"]["nodes"] if l["name"] in (LABEL, FULL)],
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
    """The order to look in. New ones and ones that wait take turns. Among each kind,
    every account's first one comes before any account's second one. Otherwise the order is
    random: a number or a date to go by would be something to collect."""
    subs = random.sample(subs, len(subs))

    def turns(some):
        seen, turn = {}, {}
        for s in some:
            turn[s["pr"]] = seen[s["author_id"]] = seen.get(s["author_id"], -1) + 1
        return sorted(some, key=lambda s: turn[s["pr"]])

    new, old = turns([s for s in subs if not s["labels"]]), turns([s for s in subs if s["labels"]])
    pairs = [x for pair in zip(new, old) for x in pair]
    n = len(pairs) // 2
    return pairs + new[n:] + old[n:]


def lowers(record, bound):
    """Whether a bound lowers a record by a hundredth or more."""
    return bound <= record * fractions.Fraction(99, 100)


def recorded_today():
    """How many submissions each account had recorded in the last day, leaving out those
    that lowered a record by a hundredth or more, and how many of all accounts did not beat
    a record."""
    accounts, others = {}, 0
    for led in data.ledgers():
        for s in led["submissions"]:
            if age(s["recordedAt"]) < datetime.timedelta(days=1):
                before, bound = fractions.Fraction(s["recordBefore"]), fractions.Fraction(s["bound"])
                if not lowers(before, bound):
                    accounts[s["accountId"]] = accounts.get(s["accountId"], 0) + 1
                others += bound >= before
    return accounts, others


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


def wait(repo, sub, body, label=LABEL):
    """Say once why a pull request waits. The label remembers that it was said."""
    if label not in sub["labels"]:
        comment(repo, sub, body)
        github.call("POST", f"/repos/{repo}/issues/{sub['pr']}/labels", {"labels": [label]})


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
        if age(sub["pushedAt"]) <= datetime.timedelta(days=cfg["waitDays"]):
            return "their check"  # GitHub can be behind a push
        close(repo, sub, "The file could not be read from your fork." + AGAIN)
        return None
    digest = hashlib.sha256(file).hexdigest()
    with tempfile.NamedTemporaryFile() as f:
        f.write(file)
        f.flush()
        results = verify.attestations(f.name, sub["head_repo"], sub["head_sha"])
    state, statement, signed_at, reason = verify.decide(results, sub, digest, same_checker)
    if state == "missing":
        if age(sub["pushedAt"]) > datetime.timedelta(days=cfg["waitDays"]):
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


def started_at(sub):
    """When the check of an accepted file was started, which is when the file was pushed. A
    run can be started again weeks later, or be held up on purpose, and fetch its content
    only then. So a run that took longer than a check can take counts from its signature."""
    try:
        run = github.call("GET", f"/repos/{sub['head_repo']}/actions/runs/{verify.run_number(sub['statement'])}")
    except urllib.error.HTTPError as err:
        if err.code != 404:
            raise
        return sub["signedAt"]
    return run["created_at"] if age(run["created_at"]) - age(sub["signedAt"]) <= REMEMBER else sub["signedAt"]


def look():
    """Decide what can be decided now, and write down the rest for `record` and `finish`."""
    repo, cfg = E["REPO"], config()
    subs = open_submissions(repo)
    data.fetch()
    held = {pr: h for pr, h in read_queue().get("held", {}).items()
            if age(h["signedAt"]) < REMEMBER and any((str(s["pr"]), s["head_sha"]) == (pr, h["head"]) for s in subs)}
    state = {"paused": bool(cfg["paused"]), "accepted": [], "waiting": [], "held": held, "errors": 0}
    if cfg["paused"]:
        state["waiting"] = [{**s, "for": "pause"} for s in subs]
        return save(state)
    room = min(cfg["looksPerSweep"], max(0, github.requests_left() - SPARE) // COST)
    until = time.monotonic() + LOOKING
    mine, same_checker = {}, verify.same_checker_as_main(data.MAIN_DIR)
    for s in subs:
        n = mine[s["author_id"]] = mine.get(s["author_id"], 0) + 1
        s["over"] = n > cfg["openPerAccount"] and not is_owner(repo, s)
        s["held"] = held.get(str(s["pr"]), {}).get("started")
    # Of the results that earlier runs kept waiting, the first one of each problem. They
    # get a quarter of the looks at most.
    first = {}
    for s in sorted((s for s in subs if s["held"]), key=lambda s: s["held"]):
        first.setdefault(s["problem"], s)
    first = random.sample(list(first.values()), len(first))[:cfg["looksPerSweep"] // 4]
    queue, extra = [*first, *in_turns(subs)], cfg["looksPerSweep"]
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
                if s.get("statement"):
                    s["started"] = started_at(s) if bound(s) < record_of(s["problem"]) else s["signedAt"]
                if s["for"]:
                    state["accepted" if s.get("statement") else "waiting"].append(s)
                if s.get("statement") and bound(s) < record_of(s["problem"]):
                    others = unseen(subs, s)[:extra]
                    queue, room, extra = others + queue, room + len(others), extra - len(others)
            s["seen"] = True
        except github.Busy:  # GitHub wants us to stop for now
            room = 0
            state["waiting"].append(s)
        except Exception:  # one pull request never stops the others, and goes behind them
            traceback.print_exc()
            print(f"::warning::#{s['pr']} could not be looked at. It is tried again.")
            state["waiting"].append(s)
            put_behind(repo, s, cfg)
        if s.get("seen"):
            held.pop(str(s["pr"]), None)
    # The first whose check was started goes first, whoever opened a pull request first. When
    # it has to wait, those behind it that would take the same record wait with it.
    ready, kept = [], set()
    for s in sorted(state["accepted"], key=lambda s: (s["started"], s["pr"])):
        if must_wait(subs, s, s["problem"] in kept):
            kept.add(s["problem"])
            s["for"] = "a look at the others"
            held[str(s["pr"])] = {"head": s["head_sha"], "started": s["started"], "signedAt": s["signedAt"]}
            state["waiting"].append(s)
        else:
            ready.append(s)
    state["accepted"] = ready
    github.set_output("accepted", "true" if state["accepted"] else "false")
    save(state)


def unseen(subs, sub):
    """The other pull requests for the same problem that this run has not looked at, in
    random order. One of them can be the original of this one."""
    left = [o for o in subs if not o.get("seen") and o["problem"] == sub["problem"]
            and o["author_id"] != sub["author_id"] and not o["bad"] and not o["over"]]
    return random.sample(left, len(left))


def must_wait(subs, sub, behind):
    """Whether a result that takes a record has to wait, because it may be a copy of another
    pull request's file. The original can be one that was not looked at, or one whose check
    is still running. It waits until it is an hour old, or up to three hours for one that is
    known to be the earlier of the two, as is one that waits itself (`behind`)."""
    if bound(sub) >= record_of(sub["problem"]) or age(sub["signedAt"]) > REMEMBER:
        return False
    left = unseen(subs, sub)
    running = [o for o in subs if o["for"] == "their check" and o["problem"] == sub["problem"]
               and o["author_id"] != sub["author_id"] and age(o["pushedAt"]) < REMEMBER]
    return behind or any(o["held"] and o["held"] < sub["started"] for o in left) \
        or bool(left or running) and age(sub["signedAt"]) < HOLD


def put_behind(repo, sub, cfg):
    """After an error: the label puts a pull request among those that wait, and one that
    fails for longer than any other can wait for its check is closed."""
    try:
        if sub["labels"] and age(sub["pushedAt"]) > datetime.timedelta(days=3 * cfg["waitDays"]):
            close(repo, sub, "Better Bound could not read this submission." + AGAIN)
        elif not sub["labels"]:
            github.call("POST", f"/repos/{repo}/issues/{sub['pr']}/labels", {"labels": [LABEL]})
    except Exception:
        traceback.print_exc()


def record_all():
    """Record the accepted ones, in order, within the limits."""
    repo, cfg, state = E["REPO"], config(), load()
    accepted, state["accepted"] = state["accepted"], []
    failed = set()  # the problems of those that could not be recorded
    while accepted:
        s = accepted.pop(0)
        try:
            data.fetch()
            accounts, others = recorded_today()
            before = record_of(s["problem"])
            if s["problem"] in failed and bound(s) < before:
                s["for"] = "its turn"  # it can be a copy of the one that failed
                state["waiting"].append(s)
                save({**state, "accepted": accepted})
                continue

            def full(x):
                return not lowers(before, bound(x)) and not is_owner(repo, x) and (
                    accounts.get(x["author_id"], 0) >= cfg["perAccountPerDay"]
                    or bound(x) >= before and others >= cfg["othersPerDay"])
            # One that is over the limit does not wait while another account behind it takes the
            # record, perhaps with a copy.
            rival = bound(s) < before and any(o["problem"] == s["problem"] and o["author_id"] != s["author_id"]
                                              and bound(o) < before and not full(o) for o in accepted)
            if full(s) and not rival and not record.done(s):
                s["for"] = "daily limit"
                state["waiting"].append(s)
                wait(repo, s, "This submission is accepted. Better Bound has recorded as many as it takes in a day, "
                     "so this one waits. It is recorded by itself, and there is nothing you have to do.", FULL)
                save({**state, "accepted": accepted})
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
            failed.add(s["problem"])
            put_behind(repo, s, cfg)
        save({**state, "accepted": accepted})


def read_queue():
    path = data.path("queue.json")
    return json.load(open(path)) if os.path.exists(path) else {}


def finish():
    """Write the queue for the website, and rebuild the website if the data changed."""
    state = load()
    waiting = sorted(state["waiting"] + state["accepted"], key=lambda s: s["pr"])
    status = {"paused": state["paused"], "count": len(waiting), "held": state["held"], "waiting": [
        {"pr": s["pr"], "account": s["author"], "openedAt": s["openedAt"], "problem": s["problem"],
         "id": s["id"], "waitingFor": s["for"]} for s in waiting[:SHOWN]]}
    stamp = now().strftime("%Y-%m-%dT%H:%M:%SZ")

    def change():
        data.build_index()  # main may have a new problem since the last record
        if {k: v for k, v in read_queue().items() if k != "changedAt"} != status:
            with open(data.path("queue.json"), "w") as f:
                json.dump({**status, "changedAt": stamp}, f, indent=2)
                f.write("\n")
        return True

    _, sha = data.commit_and_push(change, "Update the submission queue")
    if sha or state.get("changed"):
        github.call("POST", f"/repos/{E['REPO']}/actions/workflows/pages.yml/dispatches", {"ref": "main"})
    # GitHub turns the clock off in a repository that saw no change for 60 days.
    try:
        github.call("PUT", f"/repos/{E['REPO']}/actions/workflows/submissions.yml/enable")
    except urllib.error.HTTPError as err:
        print(f"::warning::could not renew the schedule: {err.code}")
    if state["errors"]:
        sys.exit(f"{state['errors']} accepted submissions could not be recorded. They are tried again next time.")


def save(state):
    with open(STATE, "w") as f:
        json.dump(state, f)


def load():
    return json.load(open(STATE))


if __name__ == "__main__":
    {"look": look, "record": record_all, "finish": finish}[sys.argv[1]]()
