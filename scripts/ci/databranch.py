"""The data branch: a local working copy, the index, and pushing with retries.

Only the jobs that run from main with write access use this, and none of them
runs or compiles anything from a submission.

The working copy has the ledgers and the files at the top. It leaves out the folder
submissions/, which has five files for every submission: git knows their names, and gets the
content of one when somebody asks for it. What a run reads and fetches so grows with the
number of ledgers, and not with everything that was ever sent in.
"""

import json
import os
import shlex
import subprocess
import time

E = os.environ
MAIN_DIR = os.path.abspath(E.get("MAIN_DIR", "main"))
DATA_DIR = os.path.abspath(E.get("DATA_DIR", "data"))


def git(*args, check=True, capture=False):
    return subprocess.run(["git", "-C", DATA_DIR, *args], check=check,
                          capture_output=capture, text=True)


def fetch():
    """Make DATA_DIR the current tip of the data branch, or a new empty one."""
    url = E.get("DATA_REMOTE") or f"https://x-access-token:{E['GITHUB_TOKEN']}@github.com/{E['REPO']}.git"
    if not os.path.isdir(DATA_DIR):
        subprocess.run(["git", "init", "-q", DATA_DIR], check=True)
        git("remote", "add", "origin", url)
        git("config", "user.name", "github-actions[bot]")
        git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
        # Take only names at first, and contents when they are needed.
        git("config", "remote.origin.promisor", "true")
        git("config", "remote.origin.partialCloneFilter", "blob:none")
        git("sparse-checkout", "set", "--cone", "--sparse-index", "problems")
    # 2 means that there is no such branch. Any other failure is a failure to reach
    # GitHub, and must not look like a project without records.
    asked = git("ls-remote", "--exit-code", "origin", "refs/heads/data", check=False, capture=True)
    if asked.returncode not in (0, 2):
        raise RuntimeError("could not ask for the data branch")
    found = asked.returncode == 0
    if found and asked.stdout.split()[0] == git("rev-parse", "-q", "--verify", "HEAD", check=False, capture=True).stdout.strip():
        git("reset", "-q", "--hard")
        git("clean", "-qfdx")
    elif found:
        git("fetch", "-q", "--depth=1", "--filter=blob:none", "origin", "data")
        git("checkout", "-q", "-B", "data", "FETCH_HEAD")
        git("reset", "-q", "--hard", "FETCH_HEAD")
        git("clean", "-qfdx")
    else:
        git("checkout", "-q", "--orphan", "data")
        git("rm", "-rqf", "--ignore-unmatch", ".")
        with open(os.path.join(DATA_DIR, "README.md"), "w") as f:
            f.write("# Better Bound records\n\nThis branch is written only by the "
                    "workflows on main. Every commit records one accepted submission "
                    "or updates the queue.\n")
    return found


def path(*parts):
    return os.path.join(DATA_DIR, *parts)


def files(problem):
    """The names of the files of each submission to a problem, by its id, with those that were just written."""
    top, out = f"submissions/{problem}/", {}
    if git("rev-parse", "-q", "--verify", "HEAD", check=False, capture=True).returncode == 0:
        for name in git("ls-tree", "-r", "-z", "--name-only", "HEAD", top, capture=True).stdout.split("\0")[:-1]:
            sid, _, rest = name[len(top):].partition("/")
            out.setdefault(sid, set()).add(rest)
    for at, _, names in os.walk(path(top)):
        out.setdefault(os.path.relpath(at, path(top)), set()).update(names)
    return {sid: names for sid, names in out.items() if names}


def content(name):
    """The bytes of a file as the data branch has it."""
    return subprocess.run(["git", "-C", DATA_DIR, "cat-file", "blob", f"HEAD:{name}"], check=True, capture_output=True).stdout


seen = {}  # what `read` has read, with what the file was then


def read(*parts):
    """A JSON file that many callers read and none of them changes. It is read again only when
    it is another one."""
    name = os.path.join(*parts)
    now = os.stat(name)
    now = now.st_ino, now.st_mtime_ns, now.st_size
    if seen.get(name, (None,))[0] != now:
        with open(name, encoding="utf-8") as f:
            seen[name] = now, json.load(f)
    return seen[name][1]


def problems():
    return read(MAIN_DIR, "site", "problems.json")


def closed():
    """The problems whose boards take nothing new. Their records stay."""
    return read(MAIN_DIR, "site", "closed.json")


def boards():
    """Every problem that has or can have records, open or closed."""
    return problems() + [c["problem"] for c in closed()]


def ledger(problem):
    """A problem's ledger, or None if nothing was recorded for it yet."""
    try:
        return read(DATA_DIR, "problems", problem, "ledger.json")
    except FileNotFoundError:
        return None


def ledgers():
    """The ledgers of all problems that have one."""
    return filter(None, (ledger(p["id"]) for p in boards()))


def ledger_tool(*args):
    # LEDGER_TOOL names a built one, which runs without Lean.
    cmd = shlex.split(E["LEDGER_TOOL"]) if E.get("LEDGER_TOOL") else ["lake", "exe", "bb-ledger"]
    out = subprocess.run([*cmd, *args], cwd=MAIN_DIR,
                         check=True, capture_output=True, text=True, timeout=600)
    return out.stdout


def build_index():
    index = []
    for p in problems():
        led = ledger(p["id"])
        if led:
            entry = {"id": p["id"], "record": led["record"],
                     "issued": led["issued"], "submissions": len(led["submissions"])}
        else:
            entry = {"id": p["id"], "record": p["initialRecord"],
                     "issued": "0", "submissions": 0}
        index.append(entry)
    with open(path("index.json"), "w") as f:
        json.dump(index, f, indent=2)
        f.write("\n")


def commit_and_push(change, message, *details):
    """Run change() on a fresh copy of the data branch, commit and push. If the
    push is refused because someone else pushed first, start again from the
    newer branch, so that nothing is lost or applied twice. change() returns
    False to give up without a commit. Returns the result of change(), with the
    new commit's hash as the second item, or None for the hash when change()
    gave up or changed nothing."""
    for attempt in range(20):
        fetch()
        result = change()
        if result is False:
            return result, None
        git("add", "-A", "--sparse")
        if git("diff", "--cached", "--quiet", check=False).returncode == 0:
            return result, None
        msg = message(result) if callable(message) else message
        git("commit", "-q", "-m", msg, *[a for d in details for a in ("-m", d)])
        if git("push", "-q", "origin", "data", check=False).returncode == 0:
            return result, git("rev-parse", "HEAD", capture=True).stdout.strip()
        time.sleep(2 + attempt)
    raise SystemExit("could not push to the data branch")
