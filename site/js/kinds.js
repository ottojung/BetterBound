// What the inputs of a problem are made of, for the files in site/inputs. There is one for each
// problem, with which inputs there are and how likely each is. The Lean files in
// BetterBound/Problems decide that. Such a file gives
//
//   takes  what each input is; see "Kinds of input"
//   draw   draws the inputs as the problem's distribution does; `random` gives numbers from 0
//          up to 1, and `share` makes sizes that much smaller
//   also   says what is wrong with inputs that are each of the right kind but do not go
//          together, or nothing
//
// Numbers are JavaScript numbers or, where these are not exact, BigInts, and a vector is an
// array, as in run.js.
import { whole } from "./run.js";

/* Kinds of input. `one` and `many` name them, and `fits` tells whether a value is one. */

const isNumber = (x) => typeof x === "number" || typeof x === "bigint";
const named = (n) => n.toLocaleString("en-US");

export const number = (least, most = Infinity) => {
  const range = most === Infinity ? `, ${least} or more` : ` from ${least} to ${named(most)}`;
  return { one: `a whole number${range}`, many: `whole numbers${range}`, fits: (x) => isNumber(x) && x >= least && x <= most };
};
export const flag = { one: "#t or #f", many: "#t and #f", fits: (x) => typeof x === "boolean" };
export const either = (a, b) => ({ one: `${a} or ${b}`, many: `the numbers ${a} and ${b}`, fits: (x) => x === a || x === b });
export const vector = (of, size = null) => ({ one: `a vector of ${size ? `${size} ` : ""}${of.many}`, many: `vectors of ${size ? `${size} ` : ""}${of.many}`,
  fits: (x) => Array.isArray(x) && (!size || x.length === size) && x.every(of.fits) });
// A kind with a name of its own, and maybe one more condition.
export const called = (one, kind, holds = () => true, many = one) => ({ one, many, fits: (x) => kind.fits(x) && holds(x) });

/* Drawing */

export const below = (random, n) => Math.floor(random() * n);
export const times = (n, f) => Array.from({ length: n }, (_, i) => f(i));
export const flips = (random, n) => times(n, () => random() < 0.5);
// A size n with probability (1/(mean+1)) * (mean/(mean+1))^n.
export const geometric = (random, mean) => Math.floor(-Math.log1p(-random()) / Math.log1p(1 / mean));
// A number of n binary digits, any of them 0 or 1.
export const binary = (random, n) => whole(BigInt(`0b0${flips(random, n).map(Number).join("")}`));
// `count` numbers of the same number of binary digits, which is `mean` on average.
export const alike = (random, count, mean) => { const width = geometric(random, mean); return times(count, () => binary(random, width)); };
// Those pairs of a list that a chance of 1 in 8 picks.
export const eighth = (random, pairs) => pairs.filter(() => random() < 1 / 8);

/* What several problems share */

export const problem = (takes, draw, also = () => "") => ({ takes, draw, also });
// One whole number, `mean` on average.
export const aNumber = (mean, least = 0) => problem([number(least)], (random, share = 1) => [least + geometric(random, (mean - least) * share)]);
// One vector, `mean` cells on average.
export const aVector = (of, mean, cell) => problem([vector(of)], (random, share = 1) => [times(geometric(random, mean * share), () => cell(random))]);
export const upTo = (most, mean) => aVector(number(0, most), mean, (random) => below(random, most + 1));
export const flags = (mean) => aVector(flag, mean, (random) => random() < 0.5);
// A task with `count` inputs, numbered from 0, each as likely as the others.
export const few = (takes, count, input) => problem(takes, (random) => input(below(random, count)));
// The k-th of the digits of i in a base.
export const digit = (i, base, k) => Math.floor(i / base ** k) % base;
export const switches = (i, n) => times(n, (k) => digit(i, 2, k) === 1);

export const ascending = (x) => x.every((n, i) => !i || x[i - 1] <= n);

export const values = (n) => called(`a vector of ${n} values, each #t or #f`, vector(flag, n));

// How many people or towns there are, and pairs of them, in order and each once.
const PAIRS = called("a vector of pairs, each a vector of two numbers", vector(vector(number(0), 2)));
export const network = (least, what, draw, also = () => "") => problem([number(least, 2000), PAIRS], draw, ([size, pairs]) => {
  if (pairs.some((p) => p.some((x) => x >= size))) return `With ${named(size)} ${what}, the last of them is number ${named(size - 1)}.`;
  return also(pairs) || (pairs.every(([a, b], i) => !i || pairs[i - 1][0] < a || (pairs[i - 1][0] === a && pairs[i - 1][1] < b)) ? ""
    : "Write each pair once, and put them in order, by the first number and then by the second.");
});

export const inOrder = (a, b) => a - b;
export const grid = called("a square grid", vector(vector(flag)), (g) => g.every((r) => r.length === g.length), "square grids, each a vector of rows of #t and #f");

// Whether changes at each letter of `s` can give `t`: it is kept, replaced or taken out, or
// kept with one more letter after it.
export function related(s, t) {
  let ends = new Set([0]);
  for (const letter of s) {
    ends = new Set([...ends].flatMap((i) => [i, i + 1, ...(t[i] === letter ? [i + 2] : [])]).filter((i) => i <= t.length));
  }
  return ends.has(t.length);
}
