"""Make up a Better Bound with any number of problems and submissions, to see what gets slow.

    python3 scripts/scale/made_up.py OUT PROBLEMS SUBMISSIONS

It writes OUT/main, a copy of this checkout with that many problems, and OUT/remote.git, a
repository whose data branch holds that many submissions. The first problems are the real ones.
The others have made-up names and texts, the inputs, program and Lean file of a real one, and
sizes like the real ones'. A few boards are crowded and many are empty: the most crowded
one has a twentieth of all submissions. Nothing here ever reaches the real records.
"""

import base64
import datetime
import json
import os
import random
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
START = datetime.datetime(2027, 1, 1, tzinfo=datetime.timezone.utc)
HEX = "0123456789abcdef"


def read(*path):
    with open(os.path.join(ROOT, *path), encoding="utf-8") as f:
        return f.read()


def write(text, *path):
    os.makedirs(os.path.dirname(os.path.join(*path)), exist_ok=True)
    with open(os.path.join(*path), "w", encoding="utf-8") as f:
        f.write(text)


def sentence(rng, words, n):
    return " ".join(rng.choice(words) for _ in range(n)).capitalize() + "."


def problems(rng, count):
    """The entries of problems.json and words.json, and the real problem that each comes from."""
    real, words = json.loads(read("site", "problems.json")), json.loads(read("site", "words.json"))
    pool = sorted(set(re.findall(r"[a-z]{2,}", " ".join(w["plain"] + w["likely"] + w["start"] + w["hint"] for w in words.values()))))
    made, texts, base = list(real[:count]), {p["id"]: words[p["id"]] for p in real[:count]}, {p["id"]: p["id"] for p in real}
    for k in range(len(real), count):
        old = real[k % len(real)]
        pid = f"{rng.choice(pool)}-{rng.choice(pool)}-{k}"[-40:].strip("-")
        base[pid] = old["id"]
        made.append({**old, "id": pid, "title": sentence(rng, pool, rng.randint(3, 8))[:-1], "summary": sentence(rng, pool, 60)})
        texts[pid] = {**words[old["id"]], "featured": False, "first": k % 50 == 0, "topic": f"{words[old['id']]['topic']} {k % 5 + 1}",
                      "plain": sentence(rng, pool, 14), "likely": sentence(rng, pool, 30), "start": sentence(rng, pool, 25), "hint": sentence(rng, pool, 15)}
    return made, texts, base


def make_main(out, made, texts, base):
    shutil.copytree(ROOT, out, ignore=shutil.ignore_patterns(".git", ".lake", "__pycache__"))
    write(json.dumps(made, indent=1), out, "site", "problems.json")
    write(json.dumps(texts, indent=1), out, "site", "words.json")
    for p in made:
        old = base[p["id"]]
        if old == p["id"]:
            continue
        for copied in ("site/inputs/{}.js", "site/programs/{}.scm", "test-submissions/{}/reference/program.scm"):
            source, target = os.path.join(ROOT, copied.format(old)), os.path.join(out, copied.format(p["id"]))
            if os.path.exists(source):
                os.makedirs(os.path.dirname(target), exist_ok=True)
                shutil.copyfile(source, target)


def crowds(rng, made, count):
    """How many submissions each problem has: the k-th most crowded has 1/k of the first one's."""
    order = rng.sample(made, len(made))
    first, sizes, left = max(1, count // 20), {}, count
    for k, p in enumerate(order):
        sizes[p["id"]] = min(left, max(first // (k + 1), 1 if k < len(order) * 0.7 else 0))
        left -= sizes[p["id"]]
    for p in rng.choices(order[1:len(order) // 2 + 1] or order, k=left):
        sizes[p["id"]] += 1
    return sizes


def board(rng, p, n, accounts):
    """A ledger with n submissions, two thirds of which lower the record."""
    from fractions import Fraction as F
    record, start, balances, entries = F(p["initialRecord"]), F(p["initialRecord"]), {}, []
    at = START - datetime.timedelta(minutes=rng.randint(10 * n + 1, 10 * n + 400000))
    for k in range(n):
        account = accounts[min(int(rng.paretovariate(0.6)) - 1, len(accounts) - 1)]
        lower = rng.random() < 0.67
        # However many there are, they take it down to a thousandth of the start in all.
        bound = record * F(round(1e9 * rng.uniform(1, 2) ** (-10 / n)), 10 ** 9) if lower else record + rng.randint(0, 50)
        bound = F(max(1, int(bound * 10 ** 6)), 10 ** 6)
        points = max(record - bound, F(0))
        after = min(record, bound)
        at += datetime.timedelta(minutes=rng.randint(1, 10))
        commit = "".join(rng.choices(HEX, k=40))
        entries.append({
            "verdict": {"reason": "accepted", "problem": p["id"], "mathlib": "b19a33db3379b26e9dd8e640ee93c4f0548fca0a",
                        "lean": "Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release)",
                        "heartbeats": rng.randint(1000, 1000000), "exportSha256": "".join(rng.choices(HEX, k=64)),
                        "exportRun": f"https://github.com/{account}/BetterBound/actions/runs/{rng.randint(10**10, 10**11)}",
                        "checkers": ["Lean 4.37.0 kernel", "con-ron (shipped with Lean 4.37.0)"], "budget": p["budget"],
                        "bound": str(bound), "axioms": ["propext", "Classical.choice", "Quot.sound"], "accepted": True},
            "recordedAt": at.strftime("%Y-%m-%dT%H:%M:%SZ"), "recordBefore": str(record), "recordAfter": str(after),
            "pr": str(rng.randint(1000, 10**6)), "points": str(points), "id": f"idea-{k}-{rng.randint(0, 999)}", "checkedBy": commit,
            "bound": str(bound), "account": account, "accountId": 1000 + accounts.index(account)})
        record = after
        if points:
            balances[account] = balances.get(account, F(0)) + points
    return {"submissions": entries, "record": str(record), "problem": p["id"], "issued": str(sum(balances.values(), F(0))),
            "initialRecord": str(start), "balances": [{"account": a, "points": str(b)} for a, b in balances.items()]}


def make_data(remote, made, base, count, rng):
    """The data branch, as one commit."""
    subprocess.run(["git", "init", "-q", "--bare", remote], check=True)
    for setting in ("uploadpack.allowFilter", "uploadpack.allowAnySHA1InWant"):  # as GitHub has them
        subprocess.run(["git", "-C", remote, "config", setting, "true"], check=True)
    proofs = "".join(read(os.path.relpath(os.path.join(d, f), ROOT)) for d, _, fs in sorted(os.walk(os.path.join(ROOT, "BetterBound")))
                     for f in sorted(fs) if f.endswith(".lean"))
    accounts = [f"{rng.choice(['ada', 'bo', 'cy', 'dee', 'eli', 'fay'])}{i}" for i in range(max(3, count // 10))]
    sizes, index = crowds(rng, made, count), []
    git = subprocess.Popen(["git", "-C", remote, "fast-import", "--quiet"], stdin=subprocess.PIPE)
    put = git.stdin.write

    def file(path, content):
        content = content.encode()
        put(f"M 100644 inline {path}\ndata {len(content)}\n".encode() + content + b"\n")

    put(b"commit refs/heads/data\ncommitter Nobody <nobody@example.org> 1798761600 +0000\ndata 7\nMade up\n")
    file("README.md", "# Made-up records\n")
    for p in made:
        n = sizes[p["id"]]
        led = board(rng, p, n, accounts)
        index.append({"id": p["id"], "record": led["record"], "issued": led["issued"], "submissions": n})
        if not n:
            continue
        file(f"problems/{p['id']}/ledger.json", json.dumps(led, indent=1) + "\n")
        r5rs = read("site", "programs", base[p["id"]] + ".scm")
        for s in led["submissions"]:
            at, folder = rng.randrange(len(proofs) - 20000), f"submissions/{p['id']}/{s['id']}/"
            note = f"; agent: Claude Code\n; model: Claude Opus {rng.randint(4, 6)}\n; {s['id']} {rng.getrandbits(200):x}\n"
            file(folder + "program.scm", note + r5rs[-900:])
            file(folder + "proof.lean", proofs[at:at + rng.randint(9000, 20000)])
            file(folder + "r5rs.scm", note + r5rs)
            file(folder + "verdict.json", json.dumps(s, indent=2) + "\n")
            # A signature is JSON with long lines of base64, which hardly gets smaller.
            file(folder + "signature.json", json.dumps({"mediaType": "application/vnd.dev.sigstore.bundle.v0.3+json",
                                                        "made up": base64.b64encode(rng.randbytes(8000)).decode(), "more": proofs[at:at + 3000]}) + "\n")
    file("index.json", json.dumps(index, indent=2) + "\n")
    file("queue.json", json.dumps({"paused": False, "count": 0, "held": {}, "waiting": [], "changedAt": "2027-01-01T00:00:00Z"}) + "\n")
    put(b"done\n")
    git.stdin.close()
    if git.wait():
        raise SystemExit("git could not import the made-up records")


def make(out, count, submissions):
    rng = random.Random(1)
    made, texts, base = problems(rng, count)
    make_main(os.path.join(out, "main"), made, texts, base)
    make_data(os.path.join(out, "remote.git"), made, base, submissions, rng)
    return made, base


if __name__ == "__main__":
    make(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
