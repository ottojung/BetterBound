// Runs a program and counts its steps, as `eval` in BetterBound/Language.lean does. Every
// procedure becomes a JavaScript function with the same effect and the same price, because a
// run takes many millions of steps. Only numbers go into that JavaScript, never text that a
// visitor wrote. scripts/site/steps.mjs compares answers, steps and errors with Lean.
//
// A whole number is a JavaScript number while it is exact there and a BigInt beyond that,
// never both, so === compares numbers. #t and #f are true and false. A vector is an array, and
// everybody who has it shares it.

// The run stopped with an error, with the reason. A traced run gives the operation's number as `op`.
export class Fault extends Error {}
// The run needs more than a browser has. The language itself has no such limit.
export class TooLarge extends Error {}
const LARGEST = 2 ** 24; // cells in one vector

const isVector = Array.isArray;
const isNumber = (x) => typeof x === "number" || typeof x === "bigint";
export const whole = (n) => (n >= Number.MIN_SAFE_INTEGER && n <= Number.MAX_SAFE_INTEGER ? Number(n) : BigInt(n));

/* What the JavaScript calls for everything that is not plain and quick */

const count = (n) => (typeof n === "bigint" && log2(n) > 100 ? "a very large number" : n.toLocaleString("en-US"));
// Any value in a few words, for a message.
const what = (x) => (isVector(x) ? "a vector" : typeof x === "boolean" ? (x ? "#t" : "#f") : count(x));
const cells = (v) => (v.length === 1 ? "1 cell" : `${count(v.length)} cells`);
const fault = (why) => { throw new Fault(why); };

// The number of binary digits after the first.
function log2(n) {
  if (typeof n === "number") return n < 2 ** 31 ? 31 - Math.clz32(n | 1) : 62 - Math.clz32(n / 2 ** 31);
  const hex = n.toString(16);
  return 4 * hex.length - 4 + log2(parseInt(hex[0], 16));
}
const abs = (n) => (n < 0 ? -n : n);
const larger = (a, b) => (a > b ? a : b);
const smaller = (a, b) => (a < b ? a : b);

const help = {
  log2,
  stopped(e, op) { if (e instanceof Fault) e.op = op; throw e; },
  // a + b or a - b and its price, where a number is large
  sum(name, a, b, pay) {
    if (!isNumber(a) || !isNumber(b)) fault(`It uses ${name} on ${what(isNumber(a) ? b : a)}, which is not a number.`);
    const r = whole(name === "+" ? BigInt(a) + BigInt(b) : BigInt(a) - BigInt(b));
    pay(log2(larger(larger(abs(a), abs(b)), abs(r))));
    return r;
  },
  // the price of a = b or a < b, likewise
  compare(name, a, b) {
    if (!isNumber(a) || !isNumber(b)) fault(`It uses ${name} on ${what(isNumber(a) ? b : a)}, which is not a number.`);
    return log2(smaller(abs(a), abs(b)));
  },
  make(n, x) {
    if (!isNumber(n)) fault(`It makes a vector whose length is ${what(n)}, which is not a number.`);
    if (n < 0) fault(`It makes a vector of length ${count(n)}.`);
    if (n > LARGEST) throw new TooLarge("The program makes a vector that is too large for this page.");
    return new Array(n).fill(x);
  },
  cell(v, i) {
    if (!isVector(v)) fault(`It looks for a cell in ${what(v)}, which is not a vector.`);
    if (!isNumber(i)) fault(`It uses ${what(i)} as the position of a cell.`);
    fault(`It looks for cell ${count(i)} of a vector with ${cells(v)}. The first cell is 0.`);
  },
  length(v) { fault(`It asks for the length of ${what(v)}, which is not a vector.`); },
  toNumber(v) {
    if (!isVector(v)) fault(`It uses vector->number on ${what(v)}, which is not a vector.`);
    let n = 0;
    for (let i = v.length - 1; i >= 0; i--) {
      if (typeof v[i] !== "boolean") fault(`It uses vector->number on a vector with ${what(v[i])} in it. All cells have to be #t or #f.`);
      n = 2 * n + v[i]; // exact for the first 53 digits
    }
    if (n <= Number.MAX_SAFE_INTEGER) return n;
    return BigInt(`0b${v.map((b) => (b ? "1" : "0")).reverse().join("")}`);
  },
  toVector(n) {
    if (!isNumber(n)) fault(`It uses number->vector on ${what(n)}, which is not a number.`);
    if (n < 0) fault(`It uses number->vector on ${count(n)}, a number below 0.`);
    return n ? Array.from(n.toString(2), (c) => c === "1").reverse() : [];
  },
};

/* The JavaScript of a program. In it, s is the steps so far, f0, f1, … are the procedures and
   v0, v1, … the names in scope. The steps that a stretch of code always takes are added up here
   and paid in one go. */

const OPERATORS = { "+": "add", "-": "sub", "=": "eq", "<": "lt", "make-vector": "make", vector: "vector", "vector-ref": "ref",
  "vector-set!": "set", "vector-length": "len", "vector->number": "toNumber", "number->vector": "toVector" };

const HEAD = `"use strict";
let s = 0, left = 0, next = 0;
const LOW = -(2 ** 30), HIGH = 2 ** 30; // between them, sums are exact and quick
const pay = (k) => { s += k; };
function tick() { const r = watch(s, left); left = r.calls; next = r.steps; }
function add(a, b) {
  if (typeof a === "number" && typeof b === "number" && a > LOW && a < HIGH && b > LOW && b < HIGH) {
    const r = a + b, x = a < 0 ? -a : a, y = b < 0 ? -b : b, z = r < 0 ? -r : r;
    s += 31 - Math.clz32(x | y | z | 1);
    return r;
  }
  return h.sum("+", a, b, pay);
}
function sub(a, b) {
  if (typeof a === "number" && typeof b === "number" && a > LOW && a < HIGH && b > LOW && b < HIGH) {
    const r = a - b, x = a < 0 ? -a : a, y = b < 0 ? -b : b, z = r < 0 ? -r : r;
    s += 31 - Math.clz32(x | y | z | 1);
    return r;
  }
  return h.sum("-", a, b, pay);
}
function price(name, a, b) {
  if (typeof a === "number" && typeof b === "number" && a > LOW && a < HIGH && b > LOW && b < HIGH) {
    const x = a < 0 ? -a : a, y = b < 0 ? -b : b;
    s += 31 - Math.clz32((x < y ? x : y) | 1);
  } else s += h.compare(name, a, b);
}
function eq(a, b) { price("=", a, b); return a === b; }
function lt(a, b) { price("<", a, b); return a < b; }
function vector(...v) { s += v.length; return v; }
function make(n, x) { const v = h.make(n, x); s += v.length; return v; }
function ref(v, i) {
  if (typeof v !== "object" || typeof i !== "number" || i < 0 || i >= v.length) h.cell(v, i);
  return v[i];
}
function set(v, i, x) {
  if (typeof v !== "object" || typeof i !== "number" || i < 0 || i >= v.length) h.cell(v, i);
  v[i] = x;
  return false;
}
function len(v) { return typeof v === "object" ? v.length : h.length(v); }
function toNumber(v) { const n = h.toNumber(v); s += v.length; return n; }
function toVector(n) { const v = h.toVector(n); s += v.length; return v; }
function traced(op, f, ...xs) { try { return f(...xs); } catch (e) { h.stopped(e, op); } }`;

// Using the value of an expression costs a step. A constant is free, and a name already
// pays when it is read.
const use = (e) => (["int", "bool", "var"].includes(e.k) ? 0 : 1);

// An expression as JavaScript, with the steps it always takes. `scope` is how many names there are.
// `trace` is a list that takes in every operation, or null: only a traced run can say which one
// stopped it, and it is slower.
function value(e, scope, trace) {
  const all = (es) => es.map((x) => { const v = value(x, scope, trace); return { js: v.js, steps: v.steps + use(x) }; });
  const call = (f, es, own) => ({ js: `${f}(${es.map((x) => x.js).join(", ")})`, steps: es.reduce((sum, x) => sum + x.steps, own) });
  switch (e.k) {
    case "int": return { js: typeof whole(e.n) === "bigint" ? `${e.n}n` : `${e.n}`, steps: 0 };
    case "bool": return { js: `${e.b}`, steps: 0 };
    case "var": return { js: `v${e.x}`, steps: 1 };
    case "op": {
      const es = all(e.es), f = OPERATORS[e.o];
      return trace ? call("traced", [{ js: `${trace.push(e) - 1}`, steps: 0 }, { js: f, steps: 0 }, ...es], 1) : call(f, es, 1);
    }
    case "call": return call(`f${e.f}`, all(e.es), 0);
    case "if": {
      const [c] = all([e.c]), branch = (x) => { const v = x ? value(x, scope, trace) : { js: "false", steps: 0 }; return v.steps ? `(s += ${v.steps}, ${v.js})` : v.js; };
      return { js: `(${c.js} !== false ? ${branch(e.t)} : ${branch(e.e)})`, steps: c.steps + 1 };
    }
    case "bind": {
      const x = value(e.e, scope, trace), b = value(e.b, scope + 1, trace);
      return { js: `(v${scope} = ${x.js}, ${b.js})`, steps: x.steps + b.steps };
    }
    default: {
      const es = e.es.map((x) => value(x, scope, trace));
      return { js: `(${es.map((x) => x.js).join(", ")})`, steps: es.reduce((sum, x) => sum + x.steps, 0) };
    }
  }
}

// The last step of procedure number `self`, as statements. `due` are steps still to pay.
function last(e, scope, self, due, out, trace) {
  const pay = (k) => { if (k) out.push(`s += ${k};`); };
  if (e.k === "bind") {
    const x = value(e.e, scope, trace);
    out.push(`v${scope} = ${x.js};`);
    last(e.b, scope + 1, self, due + x.steps, out, trace);
  } else if (e.k === "begin") {
    let sum = due;
    for (const x of e.es.slice(0, -1)) { const v = value(x, scope, trace); out.push(`${v.js};`); sum += v.steps; }
    last(e.es.at(-1), scope, self, sum, out, trace);
  } else if (e.k === "if") {
    const c = value(e.c, scope, trace);
    pay(due + c.steps + use(e.c) + 1);
    out.push(`if (${c.js} !== false) {`);
    last(e.t, scope, self, 0, out, trace);
    out.push("} else {");
    last(e.e || { k: "bool", b: false }, scope, self, 0, out, trace);
    out.push("}");
  } else if (e.k === "call" && e.f === self) {
    const es = e.es.map((x) => ({ ...value(x, scope, trace), use: use(x) }));
    es.forEach((x, i) => out.push(`const t${i} = ${x.js};`));
    es.forEach((x, i) => out.push(`v${i} = t${i};`));
    pay(es.reduce((sum, x) => sum + x.steps + x.use, due));
    out.push("continue;");
  } else {
    const v = value(e, scope, trace);
    pay(due + v.steps);
    out.push(`return ${v.js};`);
  }
}

// The most names in scope at once.
const depth = (e, n) => (e.k === "bind" ? Math.max(depth(e.e, n), depth(e.b, n + 1))
  : [...(e.es || []), ...(e.k === "if" ? [e.c, e.t, ...(e.e ? [e.e] : [])] : [])].reduce((m, x) => Math.max(m, depth(x, n)), n));

export function javascript(program, trace = null) {
  const range = (from, to) => Array.from({ length: to - from }, (_, i) => `v${from + i}`);
  const procedures = program.map(({ params, body }, self) => {
    const out = [], n = params.length, names = range(n, depth(body, n));
    last(body, n, self, 0, out, trace);
    return `function f${self}(${range(0, n).join(", ")}) {
${names.length ? `let ${names.join(", ")};\n` : ""}for (;;) {
if (--left < 0 || s >= next) tick();
${out.join("\n")}
}
}`;
  });
  return `${HEAD}
${procedures.join("\n")}
return (args) => { const answer = f${program.length - 1}(...args); return { answer, steps: s }; };`;
}

/* Values */

const DEEP = 1000; // vectors in one another; a vector that holds itself goes on for ever
const MOST = 2 ** 22; // cells in all
const deep = () => { throw new TooLarge("The vectors in one another are too much for this page to follow."); };

// Goes through a value from the outside in: `f` gets a number, #t or #f, `g` the results for a
// vector's cells.
function walk(x, f, g) {
  let cells = 0;
  const go = (y, d) => {
    if (!isVector(y)) return f(y);
    if (d > DEEP || (cells += y.length) > MOST) deep();
    return g(y.map((z) => go(z, d + 1)));
  };
  return go(x, 1);
}
const atom = (x) => (typeof x === "boolean" ? (x ? "#t" : "#f") : String(x));
const copy = (x) => walk(x, (y) => y, (ys) => ys);
// A value as an expression that makes it, (vector 1 #t), and as `write` prints it, #(1 #t).
export const text = (x) => walk(x, atom, (ys) => `(${["vector", ...ys].join(" ")})`);
export const written = (x) => walk(x, atom, (ys) => `#(${ys.join(" ")})`);
// Whether two values are the same all the way down. `b` is one that `written` can print.
export const same = (a, b) => (isVector(a) && isVector(b) ? a.length === b.length && b.every((x, i) => same(a[i], x)) : a === b);

/* A run */

const EVERY = 2 ** 20; // calls, and steps, between two looks at how far a run is
const STEPS = 1e11, CALLS = 1e10; // no run goes on for longer. A call is free, so steps alone would not end every run.

// A program ready to run: prepare(program)(args) gives { answer, steps } and leaves `args` as they
// are. It throws a Fault or a TooLarge. Now and then it calls tick(steps), which may throw to end the run.
export function prepare(program, trace = null) {
  let start;
  try { start = new Function("h", "watch", javascript(program, trace)); } catch (e) {
    throw e instanceof RangeError ? new TooLarge("The program goes too deep for this page to run.") : e;
  }
  return (args, tick = () => {}) => {
    let calls = -EVERY;
    const watch = (steps, left) => {
      tick(steps);
      calls += EVERY - Math.max(left, 0);
      if (steps > STEPS || calls > CALLS) throw new TooLarge("The program was stopped after 100 billion steps or 10 billion calls. It may need more, or it may never end.");
      return { calls: EVERY, steps: steps + EVERY };
    };
    const takes = program.at(-1).params.length;
    if (takes !== args.length) throw new Fault(`The last procedure takes ${takes} inputs, not ${args.length}.`);
    try {
      return start(help, watch)(args.map(copy));
    } catch (e) {
      if (e instanceof RangeError) throw new TooLarge("The program needs more memory than this page has.");
      throw e;
    }
  };
}

// The operation at which a run stops with an error, found by doing the run once more. null if `tick`
// ends that first.
export function culprit(program, args, tick) {
  const trace = [];
  try { prepare(program, trace)(args, tick); } catch (e) { return trace[e.op] ?? null; }
  return null;
}
