// The inputs of every problem, for trying a program on the problem's page: which ones there are,
// and how likely each is. The Lean files in BetterBound/Problems decide that. An entry has:
//
//   takes  what each input is; see "Kinds of input"
//   draw   draws the inputs as the problem's distribution does; `random` gives numbers from 0
//          up to 1, and `share` makes sizes that much smaller
//   every  lists all the inputs, where the checker runs a program on every one of them (a
//          problem's `inputsRun`); null for the other problems
//   also   says what is wrong with inputs that are each of the right kind but do not go
//          together, or nothing
//
// Reading an input is the same for all of them: it is written in the language of the programs.
// Numbers are JavaScript numbers or, where these are not exact, BigInts, and a vector is an
// array, as in run.js.
import { expressions, Refused } from "./scheme.js";
import { prepare, text, whole, Fault, TooLarge } from "./run.js";

// What a visitor wrote is not an input of the problem, with the reason in a sentence.
export class Misread extends Error {}

/* Kinds of input. `one` and `many` name them, and `fits` tells whether a value is one. */

const isNumber = (x) => typeof x === "number" || typeof x === "bigint";
const named = (n) => n.toLocaleString("en-US");

const number = (least, most = Infinity) => {
  const range = most === Infinity ? `, ${least} or more` : ` from ${least} to ${named(most)}`;
  return { one: `a whole number${range}`, many: `whole numbers${range}`, fits: (x) => isNumber(x) && x >= least && x <= most };
};
const flag = { one: "#t or #f", many: "#t and #f", fits: (x) => typeof x === "boolean" };
const either = (a, b) => ({ one: `${a} or ${b}`, many: `the numbers ${a} and ${b}`, fits: (x) => x === a || x === b });
const vector = (of, size = null) => ({ one: `a vector of ${size ? `${size} ` : ""}${of.many}`, many: `vectors of ${size ? `${size} ` : ""}${of.many}`,
  fits: (x) => Array.isArray(x) && (!size || x.length === size) && x.every(of.fits) });
// A kind with a name of its own, and maybe one more condition.
const called = (one, kind, holds = () => true, many = one) => ({ one, many, fits: (x) => kind.fits(x) && holds(x) });

/* Drawing */

const below = (random, n) => Math.floor(random() * n);
const times = (n, f) => Array.from({ length: n }, (_, i) => f(i));
const flips = (random, n) => times(n, () => random() < 0.5);
// A size n with probability (1/(mean+1)) * (mean/(mean+1))^n.
const geometric = (random, mean) => Math.floor(-Math.log1p(-random()) / Math.log1p(1 / mean));
// A number of n binary digits, any of them 0 or 1.
const binary = (random, n) => whole(BigInt(`0b0${flips(random, n).map(Number).join("")}`));
// Those pairs of a list that a chance of 1 in 8 picks.
const eighth = (random, pairs) => pairs.filter(() => random() < 1 / 8);

/* What several problems share */

const problem = (takes, draw, also = () => "") => ({ takes, draw, every: null, also });
// One whole number, `mean` on average.
const aNumber = (mean, least = 0) => problem([number(least)], (random, share = 1) => [least + geometric(random, (mean - least) * share)]);
// One vector, `mean` cells on average.
const aVector = (of, mean, cell) => problem([vector(of)], (random, share = 1) => [times(geometric(random, mean * share), () => cell(random))]);
const upTo = (most, mean) => aVector(number(0, most), mean, (random) => below(random, most + 1));
const flags = (mean) => aVector(flag, mean, (random) => random() < 0.5);
// Few inputs, number 0 to count - 1, each as likely as the others.
const few = (takes, count, input) => ({ ...problem(takes, (random) => input(below(random, count))), every: () => times(count, input) });
// The k-th of the digits of i in a base.
const digit = (i, base, k) => Math.floor(i / base ** k) % base;
const switches = (i, n) => times(n, (k) => digit(i, 2, k) === 1);

const ascending = (x) => x.every((n, i) => !i || x[i - 1] <= n);

const values = (n) => called(`a vector of ${n} values, each #t or #f`, vector(flag, n));

// How many people or towns there are, and pairs of them, in order and each once.
const PAIRS = called("a vector of pairs, each a vector of two numbers", vector(vector(number(0), 2)));
const network = (least, what, draw, also = () => "") => problem([number(least, 2000), PAIRS], draw, ([size, pairs]) => {
  if (pairs.some((p) => p.some((x) => x >= size))) return `With ${named(size)} ${what}, the last of them is number ${named(size - 1)}.`;
  return also(pairs) || (pairs.every(([a, b], i) => !i || pairs[i - 1][0] < a || (pairs[i - 1][0] === a && pairs[i - 1][1] < b)) ? ""
    : "Write each pair once, and put them in order, by the first number and then by the second.");
});

const inOrder = (a, b) => a - b;
const grid = called("a square grid", vector(vector(flag)), (g) => g.every((r) => r.length === g.length), "square grids, each a vector of rows of #t and #f");

// Whether changes at each letter of `s` can give `t`: it is kept, replaced or taken out, or
// kept with one more letter after it.
function related(s, t) {
  let ends = new Set([0]);
  for (const letter of s) {
    ends = new Set([...ends].flatMap((i) => [i, i + 1, ...(t[i] === letter ? [i + 2] : [])]).filter((i) => i <= t.length));
  }
  return ends.has(t.length);
}

/* The problems */

export const INPUTS = {
  "contains-one": flags(1),
  "sort-bytes": upTo(255, 1000),
  "sort-bytes-low-memory": upTo(255, 1000),
  palindrome: problem([called("a vector of an even number of #t and #f", vector(flag), (x) => x.length % 2 === 0)], (random, share = 1) => {
    const half = flips(random, geometric(random, 500 * share));
    return [[...half, ...(random() < 0.5 ? flips(random, half.length) : [...half].reverse())]];
  }),
  "balanced-brackets": flags(1000),
  "best-trade": aVector(either(1, -1), 1000, (random) => (random() < 0.5 ? 1 : -1)),
  "fibonacci-last-digit": aNumber(1000),
  josephus: aNumber(1000, 1),
  "take-away": aNumber(1000),
  "square-root": aNumber(1000000),
  "fewest-coins": aNumber(1000),
  "rule-30": aNumber(100000),
  "abundant-number": aNumber(100000),
  "sum-of-three-squares": aNumber(1000000000),
  "twin-primes-between-squares": aNumber(1000000000),
  "three-in-a-row": few([values(9)], 512, (i) => [switches(i, 9)]),
  "repair-bit": few([values(7)], 128, (i) => [switches(i, 7)]),
  "three-friends": network(0, "people", (random, share = 1) => {
    const size = geometric(random, 16 * share);
    return [size, eighth(random, times(size, (a) => times(size - a - 1, (i) => [a, a + 1 + i])).flat())];
  }, (pairs) => (pairs.every(([a, b]) => a < b) ? "" : "Write the smaller number of each pair first.")),
  "greatest-common-divisor": problem([number(0, 65535), number(0, 65535)], (random) => times(2, () => below(random, 65536))),
  "largest-number": upTo(255, 1000),
  "look-up": problem([number(0, 1023), called("a vector of such numbers in order, smallest first", vector(number(0, 1023)), ascending)],
    (random, share = 1) => [below(random, 1024), times(geometric(random, 1000 * share), () => below(random, 1024)).sort(inOrder)]),
  "repeated-number": upTo(65535, 100),
  "repeated-number-in-place": upTo(65535, 100),
  "count-inversions": upTo(255, 1000),
  goldbach: aNumber(1e12),
  "sort-four": few([vector(number(0, 3), 4)], 256, (i) => [times(4, (k) => digit(i, 4, k))]),
  "sort-bits": aVector(either(0, 1), 1000, (random) => below(random, 2)),
  "divisible-by-three": aNumber(1000),
  multiply: problem([number(0), number(0)], (random, share = 1) => { const width = geometric(random, 100 * share); return times(2, () => binary(random, width)); }),
  prime: aNumber(1000000),
  "find-word": problem([values(16), vector(flag)], (random, share = 1) => [flips(random, 16), flips(random, geometric(random, 1000 * share))]),
  reach: network(1, "towns", (random, share = 1) => {
    const size = 1 + geometric(random, 15 * share);
    return [size, eighth(random, times(size * size, (i) => [Math.floor(i / size), i % size]))];
  }),
  "erdos-straus": aNumber(1001, 1),
  "grid-product": problem([grid, grid], (random, share = 1) => { const size = geometric(random, 16 * share); return times(2, () => times(size, () => flips(random, size))); },
    ([a, b]) => (a.length === b.length ? "" : "Both grids need the same size.")),
  "edit-distance": problem([vector(number(0, 3)), vector(number(0, 3))], (random, share = 1) => {
    const sites = times(geometric(random, 100 * share), () => [below(random, 4), below(random, 16), below(random, 4)]);
    return [sites.map(([a]) => a), sites.flatMap(([a, change, b]) => (change === 0 ? [b] : change === 1 ? [] : change === 2 ? [a, b] : [a]))];
  }, ([s, t]) => (related(s, t) ? "" : "In this problem the second strand is always a copy of the first with a few changes, and this one is too different.")),
  "three-sat": problem([called("a vector of conditions, each a vector of 3 numbers from 1 to 12 or from -1 to -12", vector(vector(number(-12, 12), 3)), (x) => x.flat().every(Boolean))],
    (random, share = 1) => [times(geometric(random, 51 * share), () => times(3, () => (random() < 0.5 ? 1 : -1) * (1 + below(random, 12))))]),
  "count-ones": few([values(8)], 256, (i) => [switches(i, 8)]),
  "multiply-small": few([number(0, 15), number(0, 15)], 256, (i) => [i % 16, digit(i, 16, 1)]),
  "leap-year": few([number(1, 400)], 400, (i) => [i + 1]),
  "middle-of-three": few([number(0, 7), number(0, 7), number(0, 7)], 512, (i) => times(3, (k) => digit(i, 8, k))),
};

/* Reading and writing, for every problem alike */

// What to write, in words: "two whole numbers from 0 to 15".
const NUMBERS = ["no", "one", "two", "three"];
export const how = ({ takes }) => (takes.length > 1 && takes.every((k) => k.many === takes[0].many)
  ? `${NUMBERS[takes.length]} ${takes[0].many}` : takes.map((k) => k.one).join(", then "));

export const write = (args) => args.map(text).join(" ");

// The inputs that somebody wrote, `12 (+ 1 5)` for 12 and 6, or a Misread. `sample` shows
// what they look like.
export function readInputs(entry, sample, source) {
  const n = entry.takes.length, misread = (why) => { throw new Misread(why); };
  const please = `Write ${how(entry)}, like this: ${sample}`;
  let args;
  try {
    args = expressions(source).map((p) => prepare(p)([]).answer);
    write(args); // a value that has no end is none
  } catch (e) {
    if (e instanceof Refused) {
      const why = e.message.replace(/ is not a name in scope$/, " is not a value. Values are numbers, #t, #f and vectors").replace(", and not a procedure defined above", "");
      misread(`This input cannot be read: ${why}. ${please}`);
    }
    if (e instanceof Fault) misread(`This input stops with an error. ${e.message}`);
    if (e instanceof TooLarge) misread("This input is too large for this page.");
    throw e;
  }
  if (args.length !== n) misread(`This problem has ${NUMBERS[n]} ${n === 1 ? "input" : "inputs"}, and you wrote ${NUMBERS[args.length] || args.length}. ${please}`);
  if (!entry.takes.every((k, i) => k.fits(args[i]))) misread(please);
  const wrong = entry.also(args);
  if (wrong) misread(wrong);
  return args;
}
