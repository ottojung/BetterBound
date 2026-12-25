// Every problem's inputs and right answers, for trying a program on the
// problem's page. An entry has:
//
//   how     says in words how to write an input
//   sample  an input to start with
//   read    turns what a visitor wrote into an input, or throws a Misread
//   write   writes an input the way `read` takes it
//   draw    draws an input as the problem's distribution does; `random` gives
//           numbers from 0 up to 1, and `share` makes sizes that much smaller
//   every   lists all the inputs, where the checker runs a program on every one of
//           them (a problem's `inputsRun`); null for the other problems
//   cells   what the program gets: a number, or a vector of bits
//   answer  the right answer to an input; null where this page cannot tell
//   right   whether an answer is right; null where this page cannot tell
//   say     an answer in words
//   forbids the operations the problem does not allow
//
// The Lean files in BetterBound/Problems decide what is right and how likely
// each input is. Nothing here is part of a proof. CI runs every problem's proved
// reference program and compares its answers with `right`.
import { canonical, toNumber } from "./machine.js";

// What a visitor wrote is not an input of the problem, with the reason.
export class Misread extends Error {}
const misread = (why) => { throw new Misread(why); };

/* Drawing */

const below = (random, n) => Math.floor(random() * n);
const times = (n, f) => Array.from({ length: n }, (_, i) => f(i));
const flips = (random, n) => times(n, () => below(random, 2));
// A size n with probability (1/(mean+1)) * (mean/(mean+1))^n.
const geometric = (random, mean) => Math.floor(-Math.log1p(-random()) / Math.log1p(1 / mean));

// The inputs number 0 to count - 1, each as likely as the others.
const few = (count, input) => ({ every: () => times(count, input), draw: (random) => input(below(random, count)) });

/* Bits and words */

const binary = (n, width) => times(width, (i) => Math.floor(n / 2 ** i) % 2);
const packed = (numbers, width) => Uint8Array.from(numbers.flatMap((n) => binary(n, width)));
// Input number i of a problem whose inputs are n numbers of `width` bits.
const fields = (i, n, width) => times(n, (k) => Math.floor(i / 2 ** (k * width)) % 2 ** width);
const row = (bits) => (bits.length ? Array.from(bits).join(" ") : "an empty row");
const words = (text) => text.split(/[\s,]+/).filter(Boolean);
const plainly = (a) => (isRow(a) ? row(a) : a.toLocaleString("en-US"));

function bitsOf(text) {
  const bits = text.replace(/[\s,]/g, "");
  if (/[^01]/.test(bits)) misread("Write only 0s and 1s.");
  return Array.from(bits, Number);
}

function numbersOf(text, most) {
  return words(text).map((w) => (/^\d+$/.test(w) && Number(w) <= most ? Number(w)
    : misread(`${w} is not a whole number from 0 to ${most.toLocaleString("en-US")}.`)));
}

// The two parts of an input such as "12 in 5, 12, 20".
function halves(text, by, how) {
  const parts = text.split(by);
  return parts.length === 2 ? parts : misread(how);
}

/* What several problems share */

const isRow = (a) => typeof a === "object";
const same = (a, b) => (isRow(a) && isRow(b) ? a.length === b.length && a.every((bit, i) => bit === b[i]) : a === b);
const problem = (entry, answer, say) => ({
  forbids: [], every: null, ...entry, answer, say,
  right: (x, a) => { const known = answer(x); return known === null ? null : same(a, known); },
});

// A problem whose answer is yes (1) or no (0).
const decides = (entry, yes) => problem(entry, (x) => { const y = yes(x); return y === null ? null : Number(y); },
  (x, a) => (a === 1 ? "1, which means yes" : a === 0 ? "0, which means no" : plainly(a)));
// A problem whose answer is a number.
const counts = (entry, answer) => problem(entry, (x) => { const n = answer(x); return n === null ? null : canonical(n); }, (x, a) => plainly(a));
// A problem whose answer is a row of bits, which `say` puts in words.
const returns = (entry, answer, say = plainly) => problem(entry, answer, (x, a) => (isRow(a) ? say(a) : plainly(a)));

// The input is one whole number. Larger ones than a JavaScript number holds exactly are BigInts.
const number = (mean, sample, least = 0) => ({
  how: `a whole number, ${least} or more`, sample,
  read(text) {
    const digits = text.replace(/[\s,]/g, "");
    if (!/^\d+$/.test(digits) || BigInt(digits) < BigInt(least)) misread(`Write a whole number, ${least} or more.`);
    return canonical(BigInt(digits));
  },
  write: (n) => String(n),
  draw: (random, share = 1) => least + geometric(random, (mean - least) * share),
  cells: (n) => n,
});

// The input is a row of bits.
const bitRow = (sample, draw = (random, share = 1) => flips(random, geometric(random, 1000 * share))) => ({
  how: "a row of 0s and 1s", sample, read: bitsOf, write: (x) => x.join(" "), draw, cells: (x) => Uint8Array.from(x),
});

// The input is a list of numbers of `width` bits each.
const list = (width, mean, sample) => ({
  how: `whole numbers from 0 to ${(2 ** width - 1).toLocaleString("en-US")}, with commas between them`, sample,
  read: (text) => numbersOf(text, 2 ** width - 1),
  write: (x) => x.join(", "),
  draw: (random, share = 1) => times(geometric(random, mean * share), () => below(random, 2 ** width)),
  cells: (x) => packed(x, width),
});
const unpacked = (width) => (a) => (a.length % width ? row(a)
  : times(a.length / width, (i) => toNumber(a.subarray(i * width, (i + 1) * width))).join(", ") || "an empty list");

const ascending = (x) => [...x].sort((a, b) => a - b);

/* Right answers */

// The larger ones of these would keep a browser busy for minutes, so past a limit the answer is null.
const divides = (d, n) => n % d === 0;
function isPrime(n) {
  if (n > 1e14) return null;
  if (n < 4) return n > 1;
  if (divides(2, n)) return false;
  for (let d = 3; d * d <= n; d += 2) if (divides(d, n)) return false;
  return true;
}

function isAbundant(n) {
  if (n > 1e14) return null;
  let sum = n > 1 ? 1 : 0;
  for (let d = 2; d * d <= n; d++) if (divides(d, n)) sum += d + (d * d === n ? 0 : n / d);
  return sum > n;
}

function squareRoot(n) {
  let r = BigInt(n), x = r + 1n >> 1n;
  while (x < r) { r = x; x = r + BigInt(n) / r >> 1n; }
  return r;
}

// Legendre: n is the sum of three squares unless it is 4^a (8b + 7).
function threeSquares(n) {
  let m = BigInt(n);
  while (m > 0n && m % 4n === 0n) m /= 4n;
  return m % 8n !== 7n;
}

function rule30(n) {
  if (n > 200000) return null;
  let line = 1n; // the rightmost cell is the lowest bit
  for (let i = 0; i < n; i++) line ^= (line << 1n) | (line << 2n);
  return (line >> BigInt(n)) % 2n === 1n;
}

// Miller and Rabin's test. With these bases it is never wrong below 3 * 10^24.
const BASES = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];
function isLargePrime(p) {
  for (const b of BASES) if (p % b === 0n) return p === b;
  let d = p - 1n, twos = 0;
  while (d % 2n === 0n) { d /= 2n; twos++; }
  return BASES.every((b) => {
    let x = 1n;
    for (let base = b, e = d; e; e >>= 1n, base = base * base % p) if (e & 1n) x = x * base % p;
    for (let i = 0; i < twos; i++) {
      if (x === 1n || x === p - 1n) return x !== 1n || i === 0;
      x = x * x % p;
    }
    return false;
  });
}

function twinsBetweenSquares(n) {
  if (n > 1e12) return null;
  if (n > 1e6) { // the first pair comes long before the next square
    const from = BigInt(n) * BigInt(n), last = from + 2n * BigInt(n);
    for (let p = from + 5n - from % 6n; p + 2n <= last; p += 6n) if (p > from && isLargePrime(p) && isLargePrime(p + 2n)) return true;
    return false;
  }
  const from = n * n, prime = new Uint8Array(2 * n + 2).fill(1), small = new Uint8Array(n + 2);
  for (let d = 2; d <= n; d++) {
    if (small[d]) continue;
    for (let i = d * d; i <= n; i += d) small[i] = 1;
    for (let i = Math.max(d * d - from, (d - (from % d)) % d); i < prime.length; i += d) prime[i] = 0;
  }
  for (let i = 1; i + 2 < 2 * n + 1; i++) if (from + i > 1 && prime[i] && prime[i + 2]) return true;
  return false;
}

function commonDivisor(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function inversions(x) {
  let n = 0;
  const seen = new Array(256).fill(0);
  for (const v of x) { for (let u = v + 1; u < 256; u++) n += seen[u]; seen[v]++; }
  return n;
}

function bestTrade(x) {
  let best = 0, here = 0;
  for (const up of x) { here = Math.max(0, here + (up ? 1 : -1)); best = Math.max(best, here); }
  return best;
}

function balanced(x) {
  let open = 0;
  for (const bracket of x) { open += bracket ? 1 : -1; if (open < 0) return false; }
  return open === 0;
}

function changes(s, t) {
  let line = times(t.length + 1, (j) => j);
  for (let i = 0; i < s.length; i++) {
    const next = [i + 1];
    for (let j = 0; j < t.length; j++) next.push(Math.min(line[j + 1] + 1, next[j] + 1, line[j] + (s[i] === t[j] ? 0 : 1)));
    line = next;
  }
  return line[t.length];
}

const LINES = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8], [0, 4, 8], [2, 4, 6]];

// The Hamming code: the places of the 1s, counted from 1, combine to the place of the flipped bit.
const flipped = (x) => x.reduce((place, bit, i) => (bit ? place ^ (i + 1) : place), 0);
const repaired = (x) => x.map((bit, i) => (i + 1 === flipped(x) ? 1 - bit : bit));

function canReach({ size, pairs }) {
  const seen = new Set([0]);
  for (const a of seen) for (const [from, to] of pairs) if (from === a) seen.add(to);
  return seen.has(size - 1);
}

function threeKnowEachOther({ size, pairs }) {
  const knows = times(size, () => new Set());
  for (const [a, b] of pairs) { knows[a].add(b); knows[b].add(a); }
  return pairs.some(([a, b]) => [...knows[a]].some((c) => c !== b && knows[b].has(c)));
}

const holds = (choice, [unknown, value]) => ((choice >> unknown) & 1) === value;
const possible = (x) => times(4096, (choice) => choice).some((choice) => x.every((c) => c.some((s) => holds(choice, s))));

// The numbers a, b and c in an answer of the form 1…1 0 a b c, or null.
function fractions(a) {
  const w = isRow(a) ? a.indexOf(0) : -1;
  return w > 0 && a.length === 1 + 4 * w ? times(3, (i) => BigInt(toNumber(a.subarray(1 + (i + 1) * w, 1 + (i + 2) * w)))) : null;
}

/* Inputs with a form of their own */

// People or towns 0, 1, … and pairs of them.
const network = (what, link, both, sample, draw) => ({
  how: `how many ${what} there are, then the pairs, such as ${sample}. They are numbered from 0`, sample,
  read(text) {
    const [, n, rest] = /^\s*(\d+)\s*(?::([^]*))?$/.exec(text) || misread(`Write it like this: ${sample}`);
    const size = Number(n), seen = new Set();
    if (size > 2000) misread(`Use at most 2,000 ${what}.`);
    if (!both && size < 1) misread(`Use at least 1 of the ${what}.`);
    for (const part of (rest || "").split(/[,\n]/).filter((s) => s.trim())) {
      const pair = /^\s*(\d+)\s*[-–>→]+\s*(\d+)\s*$/.exec(part);
      if (!pair) misread(`"${part.trim()}" is not a pair. Write it like this: ${sample}`);
      const [a, b] = [Number(pair[1]), Number(pair[2])];
      if (Math.max(a, b) >= size) misread(`With ${size} ${what}, the numbers go from 0 to ${size - 1}.`);
      if (both && a === b) misread("Nobody counts as knowing themselves.");
      seen.add(both ? `${Math.min(a, b)} ${Math.max(a, b)}` : `${a} ${b}`);
    }
    return { size, pairs: [...seen].map((s) => s.split(" ").map(Number)) };
  },
  write: ({ size, pairs }) => (pairs.length ? `${size}: ${pairs.map((p) => p.join(link)).join(", ")}` : String(size)),
  draw,
  cells({ size, pairs }) {
    const v = new Uint8Array(size + 1 + size * size).fill(1, 0, size);
    for (const [a, b] of pairs) { v[size + 1 + a * size + b] = 1; if (both) v[size + 1 + b * size + a] = 1; }
    return v;
  },
});

const GRIDS = "1 1 / 0 1 × 1 0 / 1 1";
const gridOf = (text) => text.split("/").map(bitsOf).filter((r) => r.length);
const gridRows = (cells, size) => times(size, (i) => Array.from(cells.slice(i * size, (i + 1) * size)).join(" ")).join(" / ");
const gridProduct = ({ size, a, b }) => times(size * size, (t) => times(size, (l) => a[Math.floor(t / size) * size + l] & b[l * size + (t % size)])
  .reduce((sum, bit) => sum ^ bit, 0));

const LETTERS = "ACGT";
const strandOf = (text) => Array.from(text.replace(/\s/g, "").toUpperCase(), (c) => (LETTERS.includes(c) ? LETTERS.indexOf(c) : misread("Use only the letters A, C, G and T.")));
const strand = (s) => s.map((c) => LETTERS[c]).join("");

/* The problems */

const sorts = () => returns(list(8, 1000, "200, 3, 77"), (x) => packed(ascending(x), 8), unpacked(8));
const repeats = () => decides(list(16, 100, "7, 5, 9, 5"), (x) => new Set(x).size < x.length);

export const INPUTS = {
  "contains-one": decides(bitRow("0 0 1 0", (random, share = 1) => flips(random, geometric(random, share))), (x) => x.includes(1)),
  "sort-bytes": sorts(),
  "sort-bytes-low-memory": sorts(),
  palindrome: decides({
    ...bitRow("0 1 1 0", (random, share = 1) => {
      const n = geometric(random, 500 * share), x = flips(random, 2 * n);
      return random() < 0.5 ? x : [...x.slice(0, n), ...x.slice(0, n).reverse()];
    }),
    how: "an even number of 0s and 1s",
    read: (text) => { const x = bitsOf(text); return x.length % 2 ? misread("Write an even number of 0s and 1s.") : x; },
  }, (x) => x.every((bit, i) => bit === x[x.length - 1 - i])),
  "balanced-brackets": decides({
    ...bitRow("( ( ) ( ) )"),
    how: "a row of round brackets",
    read: (text) => (/[^()\s]/.test(text) ? misread("Write only ( and ).") : bitsOf(text.replaceAll("(", "1").replaceAll(")", "0"))),
    write: (x) => x.map((bit) => (bit ? "(" : ")")).join(" "),
  }, balanced),
  "best-trade": counts({
    ...bitRow("up, down, up, up, down"),
    how: "up or down for each day, with commas between them",
    read: (text) => words(text.toLowerCase()).map((w) => (w === "up" ? 1 : w === "down" ? 0 : misread("Write only up and down."))),
    write: (x) => x.map((bit) => (bit ? "up" : "down")).join(", "),
  }, bestTrade),
  // The last digits come round again after 60 numbers.
  "fibonacci-last-digit": counts(number(1000, "7"), (n) => {
    let [a, b] = [0, 1];
    for (let i = BigInt(n) % 60n; i > 0n; i--) [a, b] = [b, (a + b) % 10];
    return a;
  }),
  // The first digit of n in binary, moved to the end.
  josephus: counts(number(1000, "5", 1), (n) => 2n * (BigInt(n) - (1n << BigInt(n.toString(2).length - 1))) + 1n),
  // Who wins comes round again after 7 stones.
  "take-away": decides(number(1000, "7"), (n) => ![0n, 2n].includes(BigInt(n) % 7n)),
  "square-root": counts(number(1000000, "20"), squareRoot),
  // With these coins, taking the largest one that fits is best.
  "fewest-coins": counts(number(1000, "30"), (n) => {
    let left = BigInt(n), coins = 0n;
    for (const coin of [25n, 10n, 5n, 1n]) { coins += left / coin; left %= coin; }
    return coins;
  }),
  "rule-30": decides(number(100000, "3"), rule30),
  "abundant-number": decides(number(100000, "12"), isAbundant),
  "sum-of-three-squares": decides(number(1000000000, "14"), threeSquares),
  "twin-primes-between-squares": decides(number(1000000000, "3"), twinsBetweenSquares),
  "three-in-a-row": decides({
    how: "the board row by row, X for a stone and a dot for an empty square", sample: "X . . / . X . / . . X",
    read(text) {
      const x = Array.from(text.replace(/[\s/]/g, ""), (c) => (/[x1]/i.test(c) ? 1 : /[.·0_-]/.test(c) ? 0 : misread("Use X for a stone and a dot for an empty square.")));
      return x.length === 9 ? x : misread("Write 9 squares, 3 rows of 3.");
    },
    write: (x) => times(3, (i) => x.slice(3 * i, 3 * i + 3).map((bit) => (bit ? "X" : ".")).join(" ")).join(" / "),
    ...few(512, (i) => fields(i, 9, 1)),
    cells: (x) => Uint8Array.from(x),
  }, (x) => LINES.some((line) => line.every((i) => x[i]))),
  "repair-bit": returns({
    ...bitRow("1 1 1 0 0 1 0"),
    ...few(128, (i) => fields(i, 7, 1)),
    how: "seven 0s and 1s",
    read: (text) => { const x = bitsOf(text); return x.length === 7 ? x : misread("Write seven 0s and 1s."); },
  }, repaired),
  "three-friends": decides(network("people", "-", true, "4: 0-1, 1-2, 0-2", (random, share = 1) => {
    const size = geometric(random, 16 * share);
    return { size, pairs: times(size, (a) => times(size - a - 1, (i) => [a, a + 1 + i])).flat().filter(() => random() < 1 / 8) };
  }), threeKnowEachOther),
  "greatest-common-divisor": counts({
    ...list(16, 0, "12, 18"),
    how: "two whole numbers from 0 to 65,535, with a comma between them",
    read: (text) => { const x = numbersOf(text, 65535); return x.length === 2 ? x : misread("Write two whole numbers."); },
    draw: (random) => times(2, () => below(random, 65536)),
  }, ([a, b]) => commonDivisor(a, b)),
  "largest-number": counts(list(8, 1000, "200, 3, 77"), (x) => x.reduce((a, b) => Math.max(a, b), 0)),
  "look-up": decides({
    how: "a number, the word in, then a list in order, all from 0 to 1,023", sample: "5 in 2, 5, 9",
    read(text) {
      const [first, rest] = halves(text, /\bin\b/i, "Write it like this: 5 in 2, 5, 9"), wanted = numbersOf(first, 1023), x = numbersOf(rest, 1023);
      if (wanted.length !== 1) misread("Write one number before the word in.");
      if (x.some((n, i) => i && x[i - 1] > n)) misread("The list has to be in order, smallest first.");
      return { wanted: wanted[0], list: x };
    },
    write: (x) => `${x.wanted} in ${x.list.join(", ")}`,
    draw: (random, share = 1) => ({ wanted: below(random, 1024), list: ascending(times(geometric(random, 1000 * share), () => below(random, 1024))) }),
    cells: (x) => packed([x.wanted, ...x.list], 10),
  }, (x) => x.list.includes(x.wanted)),
  "repeated-number": repeats(),
  "repeated-number-in-place": { ...repeats(), forbids: ["make-vector", "number->vector"] },
  "count-inversions": counts(list(8, 1000, "5, 2, 4, 1"), inversions),
  // Checked by computer for every even number up to 4 · 10^18 (Oliveira e Silva, Herzog and Pardi, 2014).
  goldbach: decides(number(1e12, "20"), (m) => (m <= 4n * 10n ** 18n ? true : null)),
  "sort-four": returns({
    ...list(2, 0, "3, 2, 1, 0"),
    how: "four numbers from 0 to 3, with commas between them",
    read: (text) => { const x = numbersOf(text, 3); return x.length === 4 ? x : misread("Write four numbers."); },
    ...few(256, (i) => fields(i, 4, 2)),
  }, (x) => packed(ascending(x), 2), unpacked(2)),
  "sort-bits": returns(bitRow("1 0 1 0 0"), ascending),
  "divisible-by-three": decides(number(1000, "12"), (n) => BigInt(n) % 3n === 0n),
  multiply: counts({
    how: "two numbers in binary with × or * between them", sample: "110 × 101",
    read(text) {
      const x = halves(text, /[×x*]/i, "Write it like this: 110 × 101").map((part) => bitsOf(part).reverse()), width = Math.max(x[0].length, x[1].length);
      return x.map((bits) => [...bits, ...times(width - bits.length, () => 0)]);
    },
    write: (x) => x.map((bits) => [...bits].reverse().join("")).join(" × "),
    draw: (random, share = 1) => { const width = geometric(random, 100 * share); return [flips(random, width), flips(random, width)]; },
    cells: (x) => Uint8Array.from(x.flat()),
  }, ([a, b]) => BigInt(toNumber(a)) * BigInt(toNumber(b))),
  prime: decides(number(1000000, "97"), isPrime),
  "find-word": decides({
    how: "a word of sixteen 0s and 1s, the word in, then a text of 0s and 1s", sample: "1101000000000000 in 01111010000000000000",
    read(text) {
      const [word, rest] = halves(text, /in/i, "Write a word of sixteen 0s and 1s, then in, then the text.").map(bitsOf);
      return word.length === 16 ? { word, text: rest } : misread(`The word has ${word.length} digits. It needs 16.`);
    },
    write: (x) => `${x.word.join("")} in ${x.text.join("")}`,
    draw: (random, share = 1) => ({ word: flips(random, 16), text: flips(random, geometric(random, 1000 * share)) }),
    cells: (x) => Uint8Array.from([...x.word, ...x.text]),
  }, (x) => x.text.join("").includes(x.word.join(""))),
  reach: decides(network("towns", ">", false, "3: 0>1, 1>2", (random, share = 1) => {
    const size = 1 + geometric(random, 15 * share);
    return { size, pairs: times(size * size, (i) => [Math.floor(i / size), i % size]).filter(() => random() < 1 / 8) };
  }), canReach),
  // Checked by computer for every n from 2 up to 10^17 (Salez, 2014).
  "erdos-straus": {
    forbids: [],
    every: null,
    ...number(1001, "5", 1),
    answer: () => null,
    right(x, a) {
      const n = BigInt(x);
      if (isRow(a) && !a.length) return n === 1n ? true : n <= 10n ** 17n ? false : null;
      const [p, q, r] = fractions(a) || [0n, 0n, 0n];
      return p > 0n && q > 0n && r > 0n && 4n * p * q * r === n * (q * r + p * r + p * q);
    },
    say: (x, a) => { const f = fractions(a); return f ? `4/${x} = ${f.map((n) => `1/${n}`).join(" + ")}` : isRow(a) && !a.length ? "an empty row, which means none" : plainly(a); },
  },
  "grid-product": returns({
    how: `two square grids of the same size, such as ${GRIDS}`, sample: GRIDS,
    read(text) {
      const [a, b] = halves(text, /[×x*]/i, `Write it like this: ${GRIDS}`).map(gridOf), size = a.length;
      if (b.length !== size || [...a, ...b].some((r) => r.length !== size)) misread("Both grids need as many rows as columns, and the same size.");
      return { size, a: a.flat(), b: b.flat() };
    },
    write: ({ size, a, b }) => `${gridRows(a, size)} × ${gridRows(b, size)}`,
    draw: (random, share = 1) => { const size = geometric(random, 16 * share); return { size, a: flips(random, size * size), b: flips(random, size * size) }; },
    cells: ({ size, a, b }) => Uint8Array.from([...times(size, () => 1), 0, ...a, ...b]),
  }, gridProduct, (a) => { const size = Math.sqrt(a.length); return size && Number.isInteger(size) ? gridRows(a, size) : row(a); }),
  "edit-distance": counts({
    how: "two strands of the letters A, C, G and T, with a comma between them", sample: "ACGT, AGT",
    read: (text) => halves(text, ",", "Write two strands with a comma between them.").map(strandOf),
    write: (x) => x.map(strand).join(", "),
    draw(random, share = 1) {
      const sites = times(geometric(random, 100 * share), () => [below(random, 4), below(random, 16), below(random, 4)]);
      return [sites.map(([a]) => a), sites.flatMap(([a, change, b]) => (change === 0 ? [b] : change === 1 ? [] : change === 2 ? [a, b] : [a]))];
    },
    cells: ([s, t]) => Uint8Array.from([...s.map(() => 1), 0, ...packed([...s, ...t], 2)]),
  }, ([s, t]) => (s.length * t.length > 1e8 ? null : changes(s, t))),
  "three-sat": decides({
    how: "conditions with a semicolon between them. The unknowns are x0 to x11", sample: "x0 or x1 or not x2; not x0 or x3 or x2",
    read: (text) => text.split(/[;\n]/).filter((c) => c.trim()).map((c) => {
      const says = c.trim().toLowerCase().split(/\s+or\s+/).map((s) => /^(not\s+)?x(\d|1[01])$/.exec(s));
      return says.length === 3 && says.every(Boolean) ? says.map(([, not, unknown]) => [Number(unknown), not ? 0 : 1])
        : misread(`"${c.trim()}" is not a condition. Write three parts, like this: x0 or x1 or not x2`);
    }),
    write: (x) => x.map((c) => c.map(([unknown, value]) => `${value ? "" : "not "}x${unknown}`).join(" or ")).join("; "),
    draw: (random, share = 1) => times(geometric(random, 51 * share), () => times(3, () => [below(random, 12), below(random, 2)])),
    cells: (x) => Uint8Array.from(x.flat().flatMap(([unknown, value]) => [...binary(unknown, 4), value])),
  }, possible),
  "count-ones": counts({
    ...bitRow("1 0 1 1 0 0 0 0"),
    ...few(256, (i) => fields(i, 8, 1)),
    how: "eight 0s and 1s",
    read: (text) => { const x = bitsOf(text); return x.length === 8 ? x : misread("Write eight 0s and 1s."); },
  }, (x) => x.filter(Boolean).length),
  "add-two": counts({
    ...list(4, 0, "10, 3"),
    ...few(256, (i) => fields(i, 2, 4)),
    how: "two whole numbers from 0 to 15, with a comma between them",
    read: (text) => { const x = numbersOf(text, 15); return x.length === 2 ? x : misread("Write two whole numbers."); },
  }, ([a, b]) => a + b),
  "leap-year": decides({
    ...number(0, "300", 1),
    ...few(400, (i) => i + 1),
    how: "a year from 1 to 400",
    read(text) { const x = numbersOf(text, 400); return x.length === 1 && x[0] ? x[0] : misread("Write one year from 1 to 400."); },
  }, (year) => year % 4 === 0 && (year % 100 !== 0 || year === 400)),
  "middle-of-three": counts({
    ...list(3, 0, "6, 1, 4"),
    ...few(512, (i) => fields(i, 3, 3)),
    how: "three numbers from 0 to 7, with commas between them",
    read: (text) => { const x = numbersOf(text, 7); return x.length === 3 ? x : misread("Write three numbers."); },
  }, (x) => ascending(x)[1]),
};
