#!/usr/bin/env python3
"""Run the website's downloadable program files in an ordinary R5RS Scheme.

    test-program-files.py FILE.scm ...

Each file is what a visitor downloads: a comment naming the problem, the
prelude, and the program. This loads the file unchanged into chibi-scheme's R5RS
mode, calls the program on a range of inputs and checks every answer against
the problem's own definition, written here in Python. It also runs the example
in the file's comment. scripts/scheme.py, the interpreter that the site links to,
has to give the same answers on the first few.
"""

import calendar
import itertools
import math
import random
import re
import subprocess
import sys
import tempfile

import scheme


def bits_of(k, xs):
    return [(x >> i) & 1 for x in xs for i in range(k)]


def bits_of_bytes(xs):
    return bits_of(8, xs)


def vec(bits):
    return "(vector" + "".join(f" {b}" for b in bits) + ")"


def show(bits):
    return "#(" + " ".join(str(b) for b in bits) + ")"


def unmatched(x):
    """Remove "()" until none is left: a balanced row becomes empty."""
    text = "".join("()"[1 - b] for b in x)
    while "()" in text:
        text = text.replace("()", "")
    return text


def fibonacci(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def last_person(n):
    circle = list(range(1, n + 1))
    while len(circle) > 1:
        circle = circle[2:] + circle[:1]
    return circle[0]


def first_wins(n):
    wins = []
    for k in range(n + 1):
        wins.append(any(m <= k and not wins[k - m] for m in (1, 3, 4)))
    return wins[n]


def fewest_coins(n):
    best = [0]
    for k in range(1, n + 1):
        best.append(1 + min(best[k - c] for c in (1, 5, 10, 25) if c <= k))
    return best[n]


def rule_30(n):
    black = {0}
    for _ in range(n):
        black = {i for i in range(-n - 1, n + 2)
                 if (i - 1 in black) != (i in black or i + 1 in black)}
    return 0 in black


def twins_between_squares(n):
    def prime(p):
        return p > 1 and all(p % d for d in range(2, p))
    return any(prime(p) and prime(p + 2) for p in range(n * n + 1, (n + 1) ** 2 - 2))


LINES = [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8), (0, 4, 8), (2, 4, 6)]


def hamming(message):
    row = [0, 0, message[0], 0, *message[1:]]
    for check in (1, 2, 4):
        row[check - 1] = sum(row[i - 1] for i in range(1, 8) if i & check) % 2
    return row


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def goldbach_up_to(m):
    return all(any(is_prime(p) and is_prime(n - p) for p in range(2, n - 1))
               for n in range(4, m + 1, 2))


def lev(s, t):
    row = list(range(len(t) + 1))
    for i, a in enumerate(s, 1):
        new = [i]
        for j, b in enumerate(t, 1):
            new.append(min(row[j] + 1, new[j - 1] + 1, row[j - 1] + (a != b)))
        row = new
    return row[-1]


def reachable(v, grid):
    seen, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for j in range(v):
            if grid[i * v + j] and j not in seen:
                seen.add(j)
                todo.append(j)
    return v == 0 or v - 1 in seen


def xor_product(k, a, b):
    return [sum(a[i * k + l] & b[l * k + j] for l in range(k)) % 2
            for i in range(k) for j in range(k)]


def satisfiable(conds):
    return any(all(any(((choice >> u) & 1) == want for u, want in c) for c in conds)
               for choice in range(4096))


def egyptian(n):
    """A checker for an Erdős–Straus answer: three fractions, or none if there are none."""
    def check(got):
        bits = [int(b) for b in got[2:-1].split()]
        if not bits:
            return n == 1
        w = bits.index(0)
        nums = [sum(b << i for i, b in enumerate(bits[w + 1 + k * w:w + 1 + (k + 1) * w]))
                for k in range(3)]
        a, b, c = nums
        return len(bits) == 1 + 4 * w and min(nums) >= 1 and 4 * a * b * c == n * (b * c + a * c + a * b)
    return check


def yes(answer):
    return "1" if answer else "0"


# The problems whose input is one row of bits, one whole number or one list of
# numbers: how to make inputs, and the right answer.
ROWS = {
    "palindrome": lambda x: yes(x == x[::-1]),
    "balanced-brackets": lambda x: yes(unmatched(x) == ""),
    "sort-bits": lambda x: show(sorted(x)),
    "best-trade": lambda x: str(max(sum(2 * d - 1 for d in x[i:j])
                                    for i in range(len(x) + 1) for j in range(i, len(x) + 1))),
}
NUMBERS = {
    "fibonacci-last-digit": lambda n: str(fibonacci(n) % 10),
    "josephus": lambda n: str(last_person(n)),
    "take-away": lambda n: yes(first_wins(n)),
    "square-root": lambda n: str(math.isqrt(n)),
    "fewest-coins": lambda n: str(fewest_coins(n)),
    "rule-30": lambda n: yes(rule_30(n)),
    "abundant-number": lambda n: yes(sum(d for d in range(1, n) if n % d == 0) > n),
    "goldbach": lambda n: yes(goldbach_up_to(n)),
    "divisible-by-three": lambda n: yes(n % 3 == 0),
    "prime": lambda n: yes(is_prime(n)),
    "sum-of-three-squares": lambda n: yes(any(a * a + b * b + c * c == n for a in range(n + 1)
                                       for b in range(a + 1) for c in range(b + 1)
                                       if a * a <= n)),
}
LISTS = {
    "largest-number": (8, lambda x: str(max(x, default=0))),
    "count-inversions": (8, lambda x: str(sum(a > b for i, a in enumerate(x) for b in x[i:]))),
    "repeated-number": (16, lambda x: yes(len(set(x)) < len(x))),
    "repeated-number-in-place": (16, lambda x: yes(len(set(x)) < len(x))),
}


def cases(problem):
    rng = random.Random(7)
    if problem in ROWS:
        inputs = [[rng.randint(0, 1) for _ in range(n)] for n in range(7) for _ in range(4)]
        inputs += [x + x[::-1] for x in inputs] + [[1, 1, 0, 0], [1, 0, 1, 0], [1, 1, 0, 1, 0, 0]]
        return [(vec(x), ROWS[problem](x)) for x in inputs]
    if problem in NUMBERS:
        first = 1 if problem == "josephus" else 0
        last = 24 if problem == "goldbach" else 40
        return [(str(n), NUMBERS[problem](n)) for n in range(first, last)]
    if problem == "twin-primes-between-squares":
        return [(str(n), yes(twins_between_squares(n))) for n in range(11)]
    if problem in LISTS:
        k, answer = LISTS[problem]
        inputs = [[], [0], [2 ** k - 1], [5, 5], [3, 2], [2, 3], [7, 5, 9, 5]]
        inputs += [[rng.randrange(2 ** rng.choice([2, k])) for _ in range(rng.randint(0, 6))]
                   for _ in range(20)]
        return [(vec(bits_of(k, x)), answer(x)) for x in inputs]
    if problem == "three-in-a-row":
        boards = [bits_of(9, [n]) for n in range(512)]
        return [(vec(b), yes(any(all(b[i] for i in line) for line in LINES))) for b in boards]
    if problem == "repair-bit":
        runs = []
        for message in range(16):
            sent = hamming(bits_of(4, [message]))
            for flipped in range(8):
                got = [b ^ (i + 1 == flipped) for i, b in enumerate(sent)]
                runs.append((vec(got), show(sent)))
        return runs
    if problem == "three-friends":
        runs = []
        for v in [0, 1, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6]:
            knows = {frozenset(p) for p in itertools.combinations(range(v), 2) if rng.random() < 0.5}
            table = [int(frozenset((a, b)) in knows) for a in range(v) for b in range(v)]
            answer = any(all(frozenset(p) in knows for p in itertools.combinations(t, 2))
                         for t in itertools.combinations(range(v), 3))
            runs.append((vec([1] * v + [0] + table), yes(answer)))
        return runs
    if problem == "greatest-common-divisor":
        pairs = [(0, 0), (0, 7), (7, 0), (12, 18), (35, 64), (300, 45), (1, 9)]
        return [(vec(bits_of(16, p)), str(math.gcd(*p))) for p in pairs]
    if problem == "look-up":
        runs = []
        for size in list(range(8)) * 3:
            top = rng.choice([8, 1024])
            xs = sorted(rng.randrange(top) for _ in range(size))
            n = rng.randrange(top)
            runs.append((vec(bits_of(10, [n] + xs)), yes(n in xs)))
        return runs
    if problem == "contains-one":
        inputs = [[], [0], [1], [0, 0, 0], [0, 0, 1], [1, 0, 0, 0]]
        inputs += [[rng.randint(0, 1) for _ in range(rng.randint(0, 12))] for _ in range(20)]
        return [(vec(x), "1" if 1 in x else "0") for x in inputs]
    if problem in ("sort-bytes", "sort-bytes-low-memory"):
        inputs = [[], [7], [200, 3, 77], [5, 5, 1], [255, 0, 128, 64]]
        inputs += [[rng.randint(0, 255) for _ in range(rng.randint(0, 6))] for _ in range(10)]
        return [(vec(bits_of_bytes(x)), show(bits_of_bytes(sorted(x)))) for x in inputs]
    if problem == "sort-four":
        return [(vec(bits_of(8, [x])), show(bits_of(2, sorted((x >> i) & 3 for i in range(0, 8, 2)))))
                for x in range(256)]
    if problem == "multiply":
        runs = []
        for w in list(range(6)) * 3:
            a, b = rng.randrange(2 ** w), rng.randrange(2 ** w)
            runs.append((vec(bits_of(w, [a]) + bits_of(w, [b])), str(a * b)))
        return runs
    if problem == "find-word":
        runs = []
        for size in [0, 5, 15, 16, 17, 30, 40] * 3:
            word = [rng.randint(0, 1) for _ in range(16)]
            text = [rng.randint(0, 1) for _ in range(size)]
            if size >= 16 and rng.random() < 0.6:
                at = rng.randrange(size - 15)
                text[at:at + 16] = word
            found = any(text[i:i + 16] == word for i in range(size - 15))
            runs.append((vec(word + text), yes(found)))
        return runs
    if problem == "reach":
        runs = []
        for v in [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6]:
            grid = [int(rng.random() < 0.3) for _ in range(v * v)]
            runs.append((vec([1] * v + [0] + grid), yes(reachable(v, grid))))
        return runs
    if problem == "grid-product":
        runs = []
        for k in [0, 1, 1, 2, 2, 3, 3, 4]:
            a = [rng.randint(0, 1) for _ in range(k * k)]
            b = [rng.randint(0, 1) for _ in range(k * k)]
            runs.append((vec([1] * k + [0] + a + b), show(xor_product(k, a, b))))
        return runs
    if problem == "edit-distance":
        runs = []
        for _ in range(16):
            s = [rng.randrange(4) for _ in range(rng.randint(0, 4))]
            t = [rng.randrange(4) for _ in range(rng.randint(0, 4))]
            runs.append((vec([1] * len(s) + [0] + bits_of(2, s + t)), str(lev(s, t))))
        return runs
    if problem == "three-sat":
        runs = []
        for m in [0, 1, 2, 3, 5, 8, 8, 12, 16, 20]:
            conds = [[(rng.randrange(12), rng.randint(0, 1)) for _ in range(3)] for _ in range(m)]
            bits = [b for c in conds for u, want in c for b in bits_of(4, [u]) + [want]]
            runs.append((vec(bits), yes(satisfiable(conds))))
        return runs
    if problem == "erdos-straus":
        return [(str(n), egyptian(n)) for n in range(1, 13)]
    if problem == "count-ones":
        return [(vec(b), str(sum(b))) for b in itertools.product([0, 1], repeat=8)]
    if problem == "add-two":
        return [(vec(bits_of(4, [a, b])), str(a + b)) for a in range(16) for b in range(16)]
    if problem == "leap-year":
        return [(str(y), yes(calendar.isleap(y))) for y in range(1, 401)]
    if problem == "middle-of-three":
        return [(vec(bits_of(3, x)), str(sorted(x)[1])) for x in itertools.product(range(8), repeat=3)]
    sys.exit(f"no test inputs for problem {problem}")


def written(value):
    return show(value) if isinstance(value, list) else str(value)


def main(paths):
    fail = 0
    for path in paths:
        text = open(path, encoding="utf-8").read()
        problem = re.match(r"; Better Bound, ([\w-]+):", text)
        name = re.findall(r"^\(define \(([\w?!-]+) ", text, re.M)
        example = re.search(r"this prints (.*):\n;   (\(write .*\))\n", text)
        if not problem or not name or not example:
            print(f"FAIL {path}: not a program file")
            fail = 1
            continue
        problem, name = problem.group(1), name[-1]
        runs = cases(problem)
        calls = "".join(f"(write ({name} {x}))\n(newline)\n" for x, _ in runs)
        with tempfile.NamedTemporaryFile("w", suffix=".scm", delete=False) as f:
            f.write(text + "\n" + example.group(2) + "\n(newline)\n" + calls)
        out = subprocess.run(["chibi-scheme", "-xscheme.r5rs", f.name],
                             capture_output=True, text=True, timeout=600)
        got = out.stdout.split("\n")
        want = [example.group(1)] + [a for _, a in runs]
        def right(g, w):
            return w(g) if callable(w) else g == w
        if (out.returncode != 0 or len(got) < len(want)
                or not all(right(g, w) for g, w in zip(got, want))):
            print(f"FAIL {path}: {out.stderr.strip()[:300]}")
            for i, (g, w) in enumerate(zip(got, want)):
                if not right(g, w):
                    print(f"     answer {i}: got {g}, want {w}")
            fail = 1
        elif [written(scheme.answer(text, f"({name} {x})")) for x, _ in runs[:5]] != got[1:6]:
            print(f"FAIL {path}: scripts/scheme.py gives another answer")
            fail = 1
        else:
            print(f"ok   {path}: {len(want)} answers right ({problem}, {name})")
    return fail


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
