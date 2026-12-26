// How a visitor writes and reads every problem's inputs and answers, for trying a
// program on the problem's page. An entry has:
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
//   say     an answer in words; `say(x, a)` gets the input too
//
// What the right answer is does not belong here: attempt.js asks a program that is
// proved right. The Lean files in BetterBound/Problems decide what is right and how
// likely each input is.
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
const problem = (entry, say) => ({ every: null, ...entry, say });

// A problem whose answer is yes (1) or no (0).
const decides = (entry) => problem(entry, (x, a) => (a === 1 ? "1, which means yes" : a === 0 ? "0, which means no" : plainly(a)));
// A problem whose answer is a number.
const counts = (entry) => problem(entry, (x, a) => plainly(a));
// A problem whose answer is a row of bits, which `say` puts in words.
const returns = (entry, say = plainly) => problem(entry, (x, a) => (isRow(a) ? say(a) : plainly(a)));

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

const LETTERS = "ACGT";
const strandOf = (text) => Array.from(text.replace(/\s/g, "").toUpperCase(), (c) => (LETTERS.includes(c) ? LETTERS.indexOf(c) : misread("Use only the letters A, C, G and T.")));
const strand = (s) => s.map((c) => LETTERS[c]).join("");

/* The problems */

const bytes = returns(list(8, 1000, "200, 3, 77"), unpacked(8));
const repeats = decides(list(16, 100, "7, 5, 9, 5"));

export const INPUTS = {
  "contains-one": decides(bitRow("0 0 1 0", (random, share = 1) => flips(random, geometric(random, share)))),
  "sort-bytes": bytes,
  "sort-bytes-low-memory": bytes,
  palindrome: decides({
    ...bitRow("0 1 1 0", (random, share = 1) => {
      const n = geometric(random, 500 * share), x = flips(random, 2 * n);
      return random() < 0.5 ? x : [...x.slice(0, n), ...x.slice(0, n).reverse()];
    }),
    how: "an even number of 0s and 1s",
    read: (text) => { const x = bitsOf(text); return x.length % 2 ? misread("Write an even number of 0s and 1s.") : x; },
  }),
  "balanced-brackets": decides({
    ...bitRow("( ( ) ( ) )"),
    how: "a row of round brackets",
    read: (text) => (/[^()\s]/.test(text) ? misread("Write only ( and ).") : bitsOf(text.replaceAll("(", "1").replaceAll(")", "0"))),
    write: (x) => x.map((bit) => (bit ? "(" : ")")).join(" "),
  }),
  "best-trade": counts({
    ...bitRow("up, down, up, up, down"),
    how: "up or down for each day, with commas between them",
    read: (text) => words(text.toLowerCase()).map((w) => (w === "up" ? 1 : w === "down" ? 0 : misread("Write only up and down."))),
    write: (x) => x.map((bit) => (bit ? "up" : "down")).join(", "),
  }),
  "fibonacci-last-digit": counts(number(1000, "7")),
  josephus: counts(number(1000, "5", 1)),
  "take-away": decides(number(1000, "7")),
  "square-root": counts(number(1000000, "20")),
  "fewest-coins": counts(number(1000, "30")),
  "rule-30": decides(number(100000, "3")),
  "abundant-number": decides(number(100000, "12")),
  "sum-of-three-squares": decides(number(1000000000, "14")),
  "twin-primes-between-squares": decides(number(1000000000, "3")),
  "three-in-a-row": decides({
    how: "the board row by row, X for a stone and a dot for an empty square", sample: "X . . / . X . / . . X",
    read(text) {
      const x = Array.from(text.replace(/[\s/]/g, ""), (c) => (/[x1]/i.test(c) ? 1 : /[.·0_-]/.test(c) ? 0 : misread("Use X for a stone and a dot for an empty square.")));
      return x.length === 9 ? x : misread("Write 9 squares, 3 rows of 3.");
    },
    write: (x) => times(3, (i) => x.slice(3 * i, 3 * i + 3).map((bit) => (bit ? "X" : ".")).join(" ")).join(" / "),
    ...few(512, (i) => fields(i, 9, 1)),
    cells: (x) => Uint8Array.from(x),
  }),
  "repair-bit": returns({
    ...bitRow("1 1 1 0 0 1 0"),
    ...few(128, (i) => fields(i, 7, 1)),
    how: "seven 0s and 1s",
    read: (text) => { const x = bitsOf(text); return x.length === 7 ? x : misread("Write seven 0s and 1s."); },
  }),
  "three-friends": decides(network("people", "-", true, "4: 0-1, 1-2, 0-2", (random, share = 1) => {
    const size = geometric(random, 16 * share);
    return { size, pairs: times(size, (a) => times(size - a - 1, (i) => [a, a + 1 + i])).flat().filter(() => random() < 1 / 8) };
  })),
  "greatest-common-divisor": counts({
    ...list(16, 0, "12, 18"),
    how: "two whole numbers from 0 to 65,535, with a comma between them",
    read: (text) => { const x = numbersOf(text, 65535); return x.length === 2 ? x : misread("Write two whole numbers."); },
    draw: (random) => times(2, () => below(random, 65536)),
  }),
  "largest-number": counts(list(8, 1000, "200, 3, 77")),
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
  }),
  "repeated-number": repeats,
  "repeated-number-in-place": repeats,
  "count-inversions": counts(list(8, 1000, "5, 2, 4, 1")),
  goldbach: decides(number(1e12, "20")),
  "sort-four": returns({
    ...list(2, 0, "3, 2, 1, 0"),
    how: "four numbers from 0 to 3, with commas between them",
    read: (text) => { const x = numbersOf(text, 3); return x.length === 4 ? x : misread("Write four numbers."); },
    ...few(256, (i) => fields(i, 4, 2)),
  }, unpacked(2)),
  "sort-bits": returns(bitRow("1 0 1 0 0")),
  "divisible-by-three": decides(number(1000, "12")),
  multiply: counts({
    how: "two numbers in binary with × or * between them", sample: "110 × 101",
    read(text) {
      const x = halves(text, /[×x*]/i, "Write it like this: 110 × 101").map((part) => bitsOf(part).reverse()), width = Math.max(x[0].length, x[1].length);
      return x.map((bits) => [...bits, ...times(width - bits.length, () => 0)]);
    },
    write: (x) => x.map((bits) => [...bits].reverse().join("")).join(" × "),
    draw: (random, share = 1) => { const width = geometric(random, 100 * share); return [flips(random, width), flips(random, width)]; },
    cells: (x) => Uint8Array.from(x.flat()),
  }),
  prime: decides(number(1000000, "97")),
  "find-word": decides({
    how: "a word of sixteen 0s and 1s, the word in, then a text of 0s and 1s", sample: "1101000000000000 in 01111010000000000000",
    read(text) {
      const [word, rest] = halves(text, /in/i, "Write a word of sixteen 0s and 1s, then in, then the text.").map(bitsOf);
      return word.length === 16 ? { word, text: rest } : misread(`The word has ${word.length} digits. It needs 16.`);
    },
    write: (x) => `${x.word.join("")} in ${x.text.join("")}`,
    draw: (random, share = 1) => ({ word: flips(random, 16), text: flips(random, geometric(random, 1000 * share)) }),
    cells: (x) => Uint8Array.from([...x.word, ...x.text]),
  }),
  reach: decides(network("towns", ">", false, "3: 0>1, 1>2", (random, share = 1) => {
    const size = 1 + geometric(random, 15 * share);
    return { size, pairs: times(size * size, (i) => [Math.floor(i / size), i % size]).filter(() => random() < 1 / 8) };
  })),
  "erdos-straus": problem(number(1001, "5", 1), (x, a) => {
    const f = fractions(a);
    return f ? `4/${x} = ${f.map((n) => `1/${n}`).join(" + ")}` : isRow(a) && !a.length ? "an empty row, which means none" : plainly(a);
  }),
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
  }, (a) => { const size = Math.sqrt(a.length); return size && Number.isInteger(size) ? gridRows(a, size) : row(a); }),
  "edit-distance": counts({
    how: "two strands of the letters A, C, G and T, with a comma between them", sample: "ACGT, AGT",
    read: (text) => halves(text, ",", "Write two strands with a comma between them.").map(strandOf),
    write: (x) => x.map(strand).join(", "),
    draw(random, share = 1) {
      const sites = times(geometric(random, 100 * share), () => [below(random, 4), below(random, 16), below(random, 4)]);
      return [sites.map(([a]) => a), sites.flatMap(([a, change, b]) => (change === 0 ? [b] : change === 1 ? [] : change === 2 ? [a, b] : [a]))];
    },
    cells: ([s, t]) => Uint8Array.from([...s.map(() => 1), 0, ...packed([...s, ...t], 2)]),
  }),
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
  }),
  "count-ones": counts({
    ...bitRow("1 0 1 1 0 0 0 0"),
    ...few(256, (i) => fields(i, 8, 1)),
    how: "eight 0s and 1s",
    read: (text) => { const x = bitsOf(text); return x.length === 8 ? x : misread("Write eight 0s and 1s."); },
  }),
  "add-two": counts({
    ...list(4, 0, "10, 3"),
    ...few(256, (i) => fields(i, 2, 4)),
    how: "two whole numbers from 0 to 15, with a comma between them",
    read: (text) => { const x = numbersOf(text, 15); return x.length === 2 ? x : misread("Write two whole numbers."); },
  }),
  "leap-year": decides({
    ...number(0, "300", 1),
    ...few(400, (i) => i + 1),
    how: "a year from 1 to 400",
    read(text) { const x = numbersOf(text, 400); return x.length === 1 && x[0] ? x[0] : misread("Write one year from 1 to 400."); },
  }),
  "middle-of-three": counts({
    ...list(3, 0, "6, 1, 4"),
    ...few(512, (i) => fields(i, 3, 3)),
    how: "three numbers from 0 to 7, with commas between them",
    read: (text) => { const x = numbersOf(text, 7); return x.length === 3 ? x : misread("Write three numbers."); },
  }),
};
