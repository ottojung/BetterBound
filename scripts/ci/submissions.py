"""Take in submission pull requests: look for each one's signed check result, record the
accepted ones and close every pull request that is decided.

    submissions.py

The Submissions workflow runs this every few minutes, from main. One run
- looks: it goes through the open pull requests, answers those that are turned down or
  cannot be used, and notes the accepted ones;
- records the accepted ones on the boards;
- finishes: it writes queue.json for the website, and rebuilds the website if that shows
  less than the data branch has;
- and if somebody's check is running just then, stays for a few minutes and does it again
  as soon as that check has ended, so that nobody waits for the clock.

Nothing that a stranger does starts it, and no pull request can make it do more than a
fixed amount of work in one go (config/submissions.json):

- it asks for the open pull requests in one request per hundred, the oldest and the newest
  first, so that a pile of them has two ends to hide behind and covers neither. It also asks
  for those that wait, and stops asking after a few minutes;
- it looks at `looksPerSweep` of them. Half of those looks go to pull requests that it has
  not looked at yet, one from each account before a second from any. The other half go to
  those that wait, and at most a quarter to those whose author has something to do. Among equals the order is random, so nobody can stand in front. It stops
  looking after ten minutes;
- whoever started the check first goes first. A submission is public once it is pushed, so before
  a result takes a record, the script looks at the other pull requests for that problem.
  If there are too many for one run, or one's check was started earlier and is still
  running, the result waits for up to an hour, and queue.json remembers it;
- the two files of a submission have at most `maxBytes` bytes together;
- an account has at most `openPerAccount` submissions open. It gets `perAccountPerDay` a day
  recorded, not counting those that lower the record by a hundredth or more with a bound of
  ordinary length, and `mostPerAccountPerDay` a day in all. All accounts together get
  `othersPerDay` a day that do not beat the record;
- every pull request ends: it is recorded, answered and closed, or closed after
  `waitDays` days without a check result.

A submission pull request adds exactly two files, submissions/<problem>/<id>/program.scm and
proof.lean beside it, and changes nothing else. A pull request that touches nothing under
submissions/ is none of this script's business.
"""

import datetime
import fractions
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import time
import traceback
import urllib.error
import urllib.parse

sys.path.insert(0, os.path.dirname(__file__))
import databranch as data  # noqa: E402
import github  # noqa: E402
import record  # noqa: E402
import verify  # noqa: E402

E = os.environ
PATTERN = re.compile(r"submissions/([a-z0-9][a-z0-9-]{0,39})/([a-z0-9][a-z0-9-]{0,39})/(program\.scm|proof\.lean)")
NAMES = ("program.scm", "proof.lean")
# The labels say what a pull request waits for. FULL also remembers that it was told.
LABEL, NO_CHECK, FULL = "waiting", "check needed", "daily limit"
LABELS = (LABEL, NO_CHECK, FULL)
STATE = os.path.join(E.get("RUNNER_TEMP", tempfile.gettempdir()), "sweep.json")
# How many entries of the queue the website shows.
SHOWN = 100
# Requests to GitHub that one look or one answer takes at most, and how many to leave
# alone of the thousand an hour that the workflow has.
COST, SPARE = 8, 100
# How many looks every run gets while there are requests at all, and how far apart in seconds the
# runs are when the clock is quick.
LEAST, BETWEEN = 4, 300
# How long one run looks, and how long it reads one list of pull requests, in seconds.
LOOKING, LISTING = 600, 120
# How many pages of pull requests it reads from each end.
PAGES = 10
# How long a result that takes a record can be kept waiting for the others, and how long
# the queue remembers it, which leaves a few runs to look at the first one again.
HOLD, REMEMBER = datetime.timedelta(hours=1), datetime.timedelta(hours=3)
# GitHub can take this long to show a run that was just started, or the result of one that
# just ended.
LAG = datetime.timedelta(minutes=5)
# How long the author of a check that ended without a result has to start it again before
# somebody else's result for the same problem no longer waits for it.
GRACE = datetime.timedelta(minutes=20)
# How long a run stays when checks are running, how often it asks about them, in seconds,
# how many it asks about, how old they can be, and how often it looks again at most.
STAY, ASK, WATCH, YOUNG, AGAINS = 600, 20, 5, datetime.timedelta(minutes=30), 8
# How many requests a run may use up by staying, and how many it leaves to those after it.
EXTRA, RESERVE = 150, 400
# How often one pull request is told that its check is missing.
TELLS = 3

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
    """The first files of each pull request and the date of its last commit, by its id.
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
        found += pages(repo, "DESC")[0] + pages(repo, "ASC", list(LABELS))[0]
        if not found:
            raise RuntimeError("GitHub does not list the pull requests")
        found = list({p["id"]: p for p in found}.values())
    file_lists = read_files(random.sample(found, len(found)))
    out = {}
    for p in found:
        files, committed = file_lists.get(p["id"], ([], None))
        if not any(f["path"].startswith("submissions/") for f in files):
            continue
        m = next(filter(None, (PATTERN.fullmatch(f["path"]) for f in files)), None)
        author, head = p["author"] or {}, p["headRepository"] or {}
        out[p["number"]] = {
            "pr": p["number"], "openedAt": p["createdAt"], "head_sha": p["headRefOid"],
            "author": author.get("login"), "author_id": author.get("databaseId"),
            "head_repo": head.get("nameWithOwner"), "head_repo_id": head.get("databaseId"),
            "problem": m and m.group(1), "id": m and m.group(2),
            "pushedAt": pushed_at(p, committed),
            "labels": [l["name"] for l in p["labels"]["nodes"] if l["name"] in LABELS],
            "bad": malformed(p, files, m)}
    return [out[n] for n in sorted(out)]


def folder(problem, sid):
    return f"submissions/{problem}/{sid}"


def fetch_files(sub, most):
    """The two files of a submission, by name. Raises TooLarge if they have more than `most`
    bytes together."""
    out = {}
    for name in NAMES:
        out[name] = github.raw_file(sub["head_repo"], f"{folder(sub['problem'], sub['id'])}/{name}", sub["head_sha"], limit=most)
        most -= len(out[name])
    return out


def malformed(p, files, m):
    """Why this pull request cannot be a submission, or None."""
    if p["changedFiles"] != 2 or not m or {f["path"] for f in files} != {f"{folder(*m.group(1, 2))}/{name}" for name in NAMES}:
        return ("A submission adds exactly two files, submissions/<problem>/<id>/program.scm and "
                "submissions/<problem>/<id>/proof.lean, and nothing else. <problem> and <id> use lowercase letters, "
                f"digits and dashes. This pull request changes {p['changedFiles']} "
                f"{'file' if p['changedFiles'] == 1 else 'files'}.")
    if any(f["changeType"] != "ADDED" for f in files):
        return "A submission adds two new files. It does not change existing ones."
    if p["baseRefName"] != "main":
        return "A submission is a pull request against the branch main."
    if not p["author"] or not p["author"].get("databaseId") or not p["headRepository"]:
        return "The account or the fork behind this pull request no longer exists."
    old = next((c for c in data.closed() if c["id"] == m.group(1)), None)
    if old:
        return f"The board of {old['id']} is closed: {old['why']}" + (f" The problem goes on as {old['next']}." if old["next"] else "")
    if not any(q["id"] == m.group(1) for q in data.problems()):
        return f"There is no problem called {m.group(1)}."
    return None


def is_owner(repo, sub):
    return (sub["author"] or "").lower() == repo.split("/")[0].lower()


def in_turns(subs, most):
    """The order to look in, with at most so many of those that wait for their own author. New ones and ones that wait take turns. Among each kind,
    every account's first one comes before any account's second one. Otherwise the order is
    random: a number or a date to go by would be something to collect."""
    subs = random.sample(subs, len(subs))

    def turns(some):
        seen, turn = {}, {}
        for s in some:
            turn[s["pr"]] = seen[s["author_id"]] = seen.get(s["author_id"], -1) + 1
        return sorted(some, key=lambda s: turn[s["pr"]])

    new, old = turns([s for s in subs if not s["labels"]]), turns([s for s in subs if s["labels"]])
    # Those that wait for their own author take turns with the others, and are few. It costs
    # nothing to have such pull requests open, so a few accounts could otherwise use up the
    # requests of every run.
    idle = [s for s in old if NO_CHECK in s["labels"]][:most]
    old = [s for s in old if NO_CHECK not in s["labels"]]
    old = [x for pair in zip(old, idle) for x in pair] + old[len(idle):] + idle[len(old):]
    pairs = [x for pair in zip(new, old) for x in pair]
    n = len(pairs) // 2
    return pairs + new[n:] + old[n:]


def lowers(record, bound):
    """Whether a bound lowers a record by a hundredth or more, and is not a fraction with more than
    a hundred digits. Points are exact, so an account's sum grows with each long fraction, and a
    board full of them would take minutes to read."""
    return bound <= record * fractions.Fraction(99, 100) and max(bound.numerator, bound.denominator) < 10 ** 100


def recorded_today():
    """How many submissions each account had recorded in the last day, first without those that
    `lowers` a record or starts a board and then in all, and how many of all accounts did neither."""
    accounts, others = {}, 0
    yesterday = (now() - datetime.timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    for led in data.ledgers():
        for i, s in enumerate(led["submissions"]):
            if s["recordedAt"] > yesterday:
                before, bound = fractions.Fraction(s["recordBefore"]) if i else math.inf, fractions.Fraction(s["bound"])
                small, total = accounts.get(s["accountId"], (0, 0))
                accounts[s["accountId"]] = small + (not lowers(before, bound)), total + 1
                others += bound >= before
    return accounts, others


def record_of(problem):
    """A problem's record as it is now. Every bound is below that of a problem without one."""
    led = data.ledger(problem)
    return fractions.Fraction(led["record"]) if led else math.inf


def bound(sub):
    return fractions.Fraction(sub["statement"]["verdict"]["bound"])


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


def tell(repo, sub, key, body):
    """Say something that is said once for each `key`, which is part of the text, and only a
    few times in all."""
    said = github.call("GET", f"/repos/{repo}/issues/{sub['pr']}/comments?per_page=100") or []
    ours = [c["body"] for c in said if (c["user"] or {}).get("login") == "github-actions[bot]"]
    if len(said) < 100 and len(ours) < TELLS and not any(key in b for b in ours):
        comment(repo, sub, body)


def wait(repo, sub, label=LABEL, body=None):
    """Mark what a pull request waits for, and say it if there is something to say. The
    label remembers that it was said."""
    if label not in sub["labels"]:
        if body:
            comment(repo, sub, body)
        github.call("POST", f"/repos/{repo}/issues/{sub['pr']}/labels", {"labels": [label]})


STAYS = (" This pull request stays open and is looked at again every few minutes, for {days} days. "
         "There is no need to open another one.")
NOT_STARTED = (
    "No check has started in your fork for this pull request's latest commit, {key}. GitHub turns Actions off in "
    "new forks. Open https://github.com/{fork}/actions, press the green button that turns workflows on, and then "
    "start **Submit** there with **Run workflow** on this pull request's branch. With GitHub's command line it is\n\n"
    "~~~\ngh api -X PUT repos/{fork}/actions/permissions -F enabled=true -f allowed_actions=all\n"
    "gh workflow run submit.yml -R {fork} --ref YOUR-BRANCH\n~~~\n\n"
    "If there is no **Run workflow** for your branch, press **Sync fork** on the front page of your fork, and push any small "
    "change to one of the two files." + STAYS)
NO_RESULT = (
    "The check in your fork ended without a result: {key}\n\nThat page says why. If there is a mistake in a file, such "
    "as a proof that does not compile, push the corrected file to the same branch. If something else "
    "went wrong, press **Re-run all jobs** there." + STAYS)

CHECK_AGAIN = (
    "Better Bound's checker or one of its problems changed after your fork checked this submission, so it has to be "
    "checked once more. Open {key} and press **Re-run all jobs**." + STAYS)


def check_run(sub):
    """How the check of a pull request's latest commit is getting on in its author's fork:
    `running`, `ended` without a result that counts, `none`, or `unclear` while GitHub may
    still be behind. With it come the time when it was started, the time when it ended, and
    the address of its page. Only runs of submit.yml count. Others can start runs of other
    workflows for the same commit, but not of this one."""
    try:
        runs = github.call("GET", f"/repos/{sub['head_repo']}/actions/workflows/submit.yml/runs"
                                  f"?head_sha={sub['head_sha']}&per_page=20")["workflow_runs"]
    except urllib.error.HTTPError as err:
        if err.code != 404:  # which it says when Actions are off
            raise
        runs = []
    going = [r for r in runs if r["status"] != "completed"]
    if runs:
        last = max(going or runs, key=lambda r: r["updated_at"])
        return ("running" if going else "unclear" if age(last["updated_at"]) < LAG else "ended",
                min(r["created_at"] for r in runs), last["updated_at"],
                f"{last['html_url']}/attempts/{last['run_attempt']}")
    return "unclear" if age(sub["pushedAt"]) < LAG else "none", None, None, None


def rejection(v):
    """What a turned down submission is told."""
    # The reason can quote names from the submission, so it goes in a code block, where a
    # name like @someone does not notify anyone.
    text = v["reason"][:3000]
    used = ""
    if v["budget"]:  # 0 when it was turned down before the kernels had anything to check
        text += ("\n\nAxioms used: " + (", ".join(v["axioms"]) or "none"))[:1000]
        used = f"\n\nProof checking used {v['heartbeats']} of the budget of {v['budget']} thousand kernel heartbeats."
    return "Turned down:\n\n~~~\n" + text.replace("~~~", "~ ~ ~") + "\n~~~" + used


def look_at(repo, sub, cfg, same_checker):
    """Look for one submission's signed result. Returns what it waits for, or None once
    it is decided; an accepted one also gets its statement."""
    try:
        files = fetch_files(sub, cfg["maxBytes"])
    except github.TooLarge:
        close(repo, sub, f"The two files have more than {cfg['maxBytes']:,} bytes together, the most a submission can have." + AGAIN)
        return None
    except urllib.error.HTTPError as err:
        if err.code != 404:
            raise
        if age(sub["pushedAt"]) <= datetime.timedelta(days=cfg["waitDays"]):
            return "their check"  # GitHub can be behind a push
        close(repo, sub, "The files could not be read from your fork." + AGAIN)
        return None
    with tempfile.NamedTemporaryFile() as f:
        f.write(files["proof.lean"])
        f.flush()
        results = verify.attestations(f.name, sub["head_repo"], sub["head_sha"])
    state, statement, signed_at, reason = verify.decide(results, sub, verify.digests(files), same_checker)
    if state in ("missing", "old"):
        if age(sub["pushedAt"]) > datetime.timedelta(days=cfg["waitDays"]):
            close(repo, sub, f"No signed check result came in {cfg['waitDays']} days." + AGAIN)
            return None
        sub["check"], sub["checkedSince"], sub["checkEnded"], url = check_run(sub)
        wait(repo, sub)
        if state == "old" and sub["check"] == "unclear":
            sub["check"] = "ended"
        if sub["check"] in ("none", "ended"):
            text = NOT_STARTED if sub["check"] == "none" else NO_RESULT if state == "missing" else CHECK_AGAIN
            key = url or sub["head_sha"][:12]
            tell(repo, sub, key, text.format(fork=sub["head_repo"], key=key, days=cfg["waitDays"]))
            wait(repo, sub, NO_CHECK)
        elif NO_CHECK in sub["labels"]:
            github.call("DELETE", f"/repos/{repo}/issues/{sub['pr']}/labels/{urllib.parse.quote(NO_CHECK)}")
        return "their check"
    if state == "invalid":
        close(repo, sub, reason + AGAIN)
    elif state == "rejected":
        close(repo, sub, rejection(statement["verdict"]) + AGAIN)
    else:
        sub.update(statement=statement, signedAt=signed_at, signature=verify.signature(results, statement))
        return "its turn"
    return None


def started_at(sub):
    """When the check of an accepted submission was started, which is when it was pushed. A
    run can be started again weeks later, or be held up on purpose, and fetch its content
    only then. So a run that took longer than a check can take counts from its signature."""
    try:
        run = github.call("GET", f"/repos/{sub['head_repo']}/actions/runs/{verify.run_number(sub['statement'])}")
    except urllib.error.HTTPError as err:
        if err.code != 404:
            raise
        return sub["signedAt"]
    return run["created_at"] if age(run["created_at"]) - age(sub["signedAt"]) <= REMEMBER else sub["signedAt"]


def room_for_looks():
    """How many looks this run's share of the requests is enough for. What is left of this hour's is
    shared among the runs to come in it, so that no crowd can use up the end of the hour."""
    left, seconds = github.requests()
    looks = max(0, left - SPARE) // COST
    return min(looks, max(LEAST, int(looks / max(1, seconds / BETWEEN))))


def look():
    """Decide what can be decided now, and write down the rest for `record` and `finish`."""
    repo, cfg = E["REPO"], config()
    last = newest(repo)
    subs = open_submissions(repo)
    data.fetch()
    held = {pr: h for pr, h in read_queue().get("held", {}).items()
            if age(h["signedAt"]) < REMEMBER and any((str(s["pr"]), s["head_sha"]) == (pr, h["head"]) for s in subs)}
    state = {"paused": bool(cfg["paused"]), "accepted": [], "waiting": [], "held": held, "errors": 0,
             "newest": last}
    if cfg["paused"]:
        state["waiting"] = [{**s, "for": "pause"} for s in subs]
        return save(state)
    room = min(cfg["looksPerSweep"], room_for_looks())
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
    queue, extra = [*first, *in_turns(subs, cfg["looksPerSweep"] // 4)], cfg["looksPerSweep"]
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
    for s in subs:
        if "for" not in s:
            s["for"] = "their check"
            state["waiting"].append(s)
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
    save(state)


def unseen(subs, sub):
    """The other pull requests for the same problem that this run has not looked at, in
    random order. One of them can be the original of this one."""
    left = [o for o in subs if not o.get("seen") and o["problem"] == sub["problem"]
            and o["author_id"] != sub["author_id"] and not o["bad"] and not o["over"]]
    return random.sample(left, len(left))


def must_wait(subs, sub, behind):
    """Whether a result that takes a record has to wait, because it may be a copy of another
    pull request's. The original can be one that was not looked at, or one whose check
    is still running. It waits until it is an hour old, or up to three hours for one that is
    known to be the earlier of the two, as is one that waits itself (`behind`)."""
    if bound(sub) >= record_of(sub["problem"]) or age(sub["signedAt"]) > REMEMBER:
        return False
    left = unseen(subs, sub)
    # Only a check that was started before this one's can be the original's. One that ended
    # without a result may have failed by accident, so its author gets a moment to start it again.
    running = [o for o in subs if o["for"] == "their check" and o["problem"] == sub["problem"]
               and o["author_id"] != sub["author_id"] and age(o["pushedAt"]) < REMEMBER
               and (o.get("check", "unclear") in ("running", "unclear")
                    or o["check"] == "ended" and age(o["checkEnded"]) < GRACE)
               and not (o.get("checkedSince") and age(o["checkedSince"]) < age(sub["started"]))]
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
                small, total = accounts.get(x["author_id"], (0, 0))
                return not is_owner(repo, x) and (
                    total >= cfg["mostPerAccountPerDay"]
                    or not lowers(before, bound(x)) and small >= cfg["perAccountPerDay"]
                    or bound(x) >= before and others >= cfg["othersPerDay"])
            # One that is over the limit does not wait while another account behind it takes the
            # record, perhaps with a copy.
            rival = bound(s) < before and any(o["problem"] == s["problem"] and o["author_id"] != s["author_id"]
                                              and bound(o) < before and not full(o) for o in accepted)
            if full(s) and not rival and not record.done(s):
                s["for"] = "daily limit"
                state["waiting"].append(s)
                wait(repo, s, FULL, "This submission is accepted. Better Bound has recorded as many as it takes in a day, "
                     "so this one waits. It is recorded by itself, and there is nothing you have to do.")
                save({**state, "accepted": accepted})
                continue
            said = record.record(repo, s, fetch_files(s, cfg["maxBytes"]))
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


def website_behind():
    """Whether the newest build of the website failed or was started before the newest change
    on the data branch. GitHub can lose the request for one, or fail in it."""
    changed = data.git("log", "-1", "--format=%cI", capture=True).stdout.strip()
    try:
        runs = github.call("GET", f"/repos/{E['REPO']}/actions/workflows/pages.yml/runs?per_page=5&branch=main")
    except urllib.error.HTTPError as err:
        print(f"::warning::could not ask about the website: {err.code}")
        return False
    newest = max(runs["workflow_runs"], key=lambda r: r["created_at"], default=None)
    return newest is None or newest["conclusion"] not in (None, "success") or age(newest["created_at"]) > age(changed)


def renew_clocks():
    """GitHub turns the clocks off in a repository that saw no change for 60 days, counted anew
    when a workflow is turned on again. That seems to set its clock anew too, which makes the next
    start late, so it is done rarely."""
    for name in ("submissions.yml", "wake.yml"):
        path = f"/repos/{E['REPO']}/actions/workflows/{name}"
        try:
            if age(github.call("GET", path)["updated_at"]) > datetime.timedelta(days=20):
                github.call("PUT", path + "/enable")
        except urllib.error.HTTPError as err:
            print(f"::warning::could not renew the clock of {name}: {err.code}")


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
    if sha or state.get("changed") or website_behind():
        github.call("POST", f"/repos/{E['REPO']}/actions/workflows/pages.yml/dispatches", {"ref": "main"})
    renew_clocks()
    if state["errors"]:
        sys.exit(f"{state['errors']} accepted submissions could not be recorded. They are tried again next time.")


def main_moved():
    """Whether main has changed since this run fetched it. Then this run works with old
    settings or an old checker, and leaves the rest to the next one."""
    def git(*args):
        return subprocess.run(["git", "-C", data.MAIN_DIR, *args], check=True, capture_output=True, text=True,
                              timeout=60).stdout.split()[0]
    return git("ls-remote", "origin", "refs/heads/main") != git("rev-parse", "HEAD")


def news(until, least):
    """Stay while checks are running, until a time and until there are only so many requests
    left. Says yes as soon as one of them has ended or a new pull request came in, and no when
    it is time to go."""
    state = load()
    watched = [s for s in state["waiting"] if s["for"] == "their check" and s.get("check") in ("running", "unclear")
               and age(s.get("checkedSince") or s["pushedAt"]) < YOUNG]
    # With more to do than fits in one look, another look now would only use up the
    # requests that the next runs need.
    if state["paused"] or not watched or any(s["for"] == "its turn" for s in state["waiting"]):
        return False
    watched, asked = random.sample(watched, min(WATCH, len(watched))), time.monotonic()
    print(f"Staying for the checks of {', '.join('#' + str(s['pr']) for s in watched)}")
    while time.monotonic() < until and github.requests()[0] > least:
        time.sleep(ASK)
        if main_moved():
            return False
        if any(check_run(s)[0] != s["check"] for s in watched) or newest(E["REPO"]) > state["newest"]:
            return True
        if any(s["check"] == "unclear" for s in watched) and time.monotonic() - asked > 3 * ASK:
            return True
    return False


def newest(repo):
    """The number of the newest pull request."""
    last = github.call("GET", f"/repos/{repo}/pulls?state=all&sort=created&direction=desc&per_page=1")
    return last[0]["number"] if last else 0


def run():
    """Look, record and finish, and again when there is news while this run stays."""
    until, failed, least = time.monotonic() + STAY, None, None
    for _ in range(AGAINS):
        look()
        try:
            if load()["accepted"] and not main_moved():
                record_all()
            finish()
        except SystemExit as err:  # what failed is tried again, and the others go on
            failed = err
        if least is None:
            least = max(RESERVE, github.requests()[0] - EXTRA)
        try:
            if not news(until, least):
                break
        except Exception:  # what this run was for is done
            traceback.print_exc()
            break
    if failed:
        raise failed


def save(state):
    with open(STATE, "w") as f:
        json.dump(state, f)


def load():
    return json.load(open(STATE))


if __name__ == "__main__":
    run()
