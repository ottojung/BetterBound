"""See that everything stays quick with thousands of problems and tens of thousands of submissions.

    python3 scripts/scale/test.py [PROBLEMS SUBMISSIONS]

It makes up that many, 5,000 and 50,000 by default (made_up.py), and does with them what GitHub's
machines do with the real ones: records submissions, checks all boards and builds the website. It
fails if a step takes longer or something gets larger than the table below allows. The limits are
for the default size. For a smaller one the times go down to a third and the sizes to a twentieth,
but what one visitor loads must stay small at any size. They leave room for a slow machine, and are
far below what would break: a run's 20 minutes ($id-7562167616970967) and the gigabyte
that GitHub Pages takes. Run `scripts/ci/tool.sh bb-ledger` before.
"""

import gzip
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path[:0] = [HERE, os.path.join(ROOT, "scripts", "ci")]
import made_up  # noqa: E402

FULL = 50000
LIMITS = {
    "fetch the ledgers for recording": (60, "s"),
    "record one submission on the most crowded board": (15, "s"),
    "fetch the names of all files": (30, "s"),
    "check all boards": (60, "s"),
    "build the website": (180, "s"),
    "fetched for recording": (200, "MB"),
    "fetched for the website": (300, "MB"),
    "the website": (600, "MB"),
    "files in the website": (40000, ""),
    # What one visitor or agent loads, compressed. These do not shrink with the size.
    "every page's data": (0.02, "MB"),
    "the list of problems": (1, "MB"),
    "the largest board": (0.3, "MB"),
    "the largest page": (0.1, "MB"),
    "the largest text for agents": (0.05, "MB"),
}
VISITOR = list(LIMITS)[-5:]


def size(folder):
    return sum(os.path.getsize(os.path.join(at, f)) for at, _, files in os.walk(folder) for f in files) / 1e6


def zipped(*path):
    with open(os.path.join(*path), "rb") as f:
        return len(gzip.compress(f.read())) / 1e6


def largest(folder):
    return max((os.path.join(at, f) for at, _, files in os.walk(folder) for f in files), key=os.path.getsize)


def record(tmp, found, timed):
    """Record three submissions as the Submissions workflow does."""
    os.environ.update(REPO="owner/repo", GITHUB_TOKEN="x", DATA_REMOTE=f"file://{tmp}/remote.git", MAIN_DIR=f"{tmp}/main", DATA_DIR=f"{tmp}/data",
                      LEDGER_TOOL=os.path.join(ROOT, ".lake", "build", "bin", "bb-ledger"))
    os.chdir(tmp)
    import databranch as data
    import submissions
    import verify
    timed("fetch the ledgers for recording", data.fetch)
    found["fetched for recording"] = size(data.path(".git"))
    crowded = max(data.ledgers(), key=lambda led: len(led["submissions"]))["problem"]
    for n in range(3):
        files = {"program.scm": b"(define (f x) x)\n", "proof.lean": b"import X\n"}
        verdict = {"accepted": True, "reason": "accepted", "problem": crowded, "bound": str(submissions.record_of(crowded) / 2),
                   "r5rs": "(define (f x) x)\n", "checkers": ["Lean", "con-ron"], "budget": 9, "heartbeats": 5, "axioms": []}
        sub = {"problem": crowded, "id": f"scale-{n}", "pr": 10 ** 7 + n, "author": "zoe", "author_id": 7, "signature": {"made": "up"},
               "statement": {"verdict": verdict, "files": verify.digests(files), "lean": "Lean", "mathlib": "m", "exportSha256": "0",
                             "run": "https://github.com/zoe/fork/actions/runs/1", "checkerCommit": "1" * 40}}

        def one():
            data.fetch()
            submissions.recorded_today()
            return submissions.record.record("owner/repo", sub, files)
        said = timed("record one submission on the most crowded board", one)
        if not said.startswith("Accepted"):
            raise SystemExit(said)


def main():
    problems, count = map(int, sys.argv[1:] or (FULL // 10, FULL))
    found = {}

    def timed(what, do):
        start = time.monotonic()
        result = do()
        found[what] = max(found.get(what, 0), time.monotonic() - start)
        return result

    with tempfile.TemporaryDirectory() as tmp:
        made_up.make(tmp, problems, count)
        print(f"{problems:,} problems, {count:,} submissions, {size(f'{tmp}/remote.git'):,.0f} MB on the data branch", flush=True)
        record(tmp, found, timed)
        site, data = f"{tmp}/site", f"{tmp}/records"

        def run(*command):
            return lambda: subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
        timed("fetch the names of all files", run(f"{ROOT}/scripts/ci/fetch_data.sh", data, f"file://{tmp}/remote.git"))
        timed("check all boards", run("python3", f"{tmp}/main/scripts/ci/check_data.py", data))
        timed("build the website", run("python3", f"{tmp}/main/scripts/site/build.py", "--data", data, "--out", site))
        found.update({
            "fetched for the website": size(data), "the website": size(site),
            "files in the website": sum(len(files) for _, _, files in os.walk(site)),
            "every page's data": zipped(site, "data", "site.json"), "the list of problems": zipped(site, "data", "problems.json"),
            "the largest board": zipped(largest(f"{site}/data/boards")),
            "the largest page": max(zipped(largest(f"{site}/problem")), zipped(site, "problems", "index.html")),
            "the largest text for agents": max(zipped(largest(f"{site}/agents")), zipped(site, "agents.txt"))})
    slow = False
    for what, (limit, unit) in LIMITS.items():
        limit *= 1 if what in VISITOR else min(1, max(1 / 3 if unit == "s" else 1 / 20, count / FULL))
        slow |= found[what] > limit
        print(f"{'ok  ' if found[what] <= limit else 'FAIL'} {what}: {found[what]:,.2f} {unit}, at most {limit:,.2f}")
    sys.exit(slow)


if __name__ == "__main__":
    main()
