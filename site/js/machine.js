// Runs a translated program and counts its steps, as BetterBound/Machine.lean
// does. Every statement becomes JavaScript with the same effect and the same
// price, because a sorting run takes hundreds of millions of steps. Only
// register numbers and literal numbers go into that JavaScript, never text a
// visitor wrote. CI compares answers, steps and errors with the Lean machine
// (scripts/site/steps.mjs).
//
// A whole number is a JavaScript number while it is exact there and a BigInt
// beyond that, never both, so === compares numbers. A vector is a Uint8Array
// with one bit in each cell, and copying a variable shares it.

// The run stopped with an error, after `steps` steps.
export class Fault extends Error {
  constructor(message, steps) { super(message); this.steps = steps; }
}
// A vector too large for a browser. The official machine has no such limit.
export class TooLarge extends Error {}
const LARGEST = 2 ** 25;

const isVector = (x) => typeof x === "object";
export const canonical = (n) => (n >= Number.MIN_SAFE_INTEGER && n <= Number.MAX_SAFE_INTEGER ? Number(n) : BigInt(n));

function vector(length) {
  if (length > LARGEST) throw new TooLarge("The program makes a vector that is too large for this page.");
  return new Uint8Array(Number(length));
}

export const digits = (n) => (n === 0 || n === 0n ? 0 : n.toString(2).length);

function toBits(n) {
  const text = digits(n) ? n.toString(2) : "", v = vector(text.length);
  for (let i = 0; i < v.length; i++) v[i] = text.charCodeAt(v.length - 1 - i) - 48;
  return v;
}

export function toNumber(v) {
  let top = v.length;
  while (top > 0 && !v[top - 1]) top--;
  if (top <= 53) {
    let n = 0;
    for (let i = top - 1; i >= 0; i--) n = 2 * n + v[i];
    return n;
  }
  const hex = [];
  for (let i = (top + 3 >> 2) * 4 - 4; i >= 0; i -= 4) {
    hex.push((v[i] + 2 * (v[i + 1] || 0) + 4 * (v[i + 2] || 0) + 8 * (v[i + 3] || 0)).toString(16));
  }
  return BigInt(`0x${hex.join("")}`);
}

/* What the JavaScript calls for everything that is not a plain step */

const count = (n) => n.toLocaleString("en-US");
const help = {
  // x + k for a number that is large, or an error for a vector
  add(x, k, steps) {
    if (isVector(x)) throw new Fault("It adds to or subtracts from a vector.", steps);
    return canonical(BigInt(x) + BigInt(k));
  },
  make(n, steps) {
    if (isVector(n)) throw new Fault("It makes a vector whose length is itself a vector.", steps);
    if (n < 0) throw new Fault(`It makes a vector of length ${count(n)}.`, steps);
    return vector(n);
  },
  toNumber(v, steps) {
    if (!isVector(v)) throw new Fault("It uses vector->number on a number.", steps);
    return toNumber(v);
  },
  toBits(n, steps) {
    if (isVector(n)) throw new Fault("It uses number->vector on a vector.", steps);
    if (n < 0) throw new Fault(`It uses number->vector on ${count(n)}, a number below 0.`, steps);
    return toBits(n);
  },
  cell(v, i, steps) {
    if (!isVector(v)) throw new Fault("It looks for a cell in a number, not in a vector.", steps);
    if (isVector(i)) throw new Fault("It uses a vector as the position of a cell.", steps);
    throw new Fault(`It looks for cell ${count(i)} of a vector with ${v.length === 1 ? "1 cell" : `${count(v.length)} cells`}. The first cell is 0.`, steps);
  },
  bit(b, steps) {
    throw new Fault(`It stores ${isVector(b) ? "a vector" : count(b)} in a cell, which holds only 0 or 1.`, steps);
  },
  length(steps) { throw new Fault("It asks for the length of a number.", steps); },
  compare(steps) { throw new Fault("It compares a vector with =, which only compares numbers.", steps); },
};

// The JavaScript of a program. In it, r0, r1, … are the registers, s the steps
// so far, w the largest number put in a register (ignoring its sign) and m the
// cells of the vectors made, plus one for each vector. `due` holds the steps of
// the straight stretch being written, added to s only where the stretch ends.
export function javascript(main, registers) {
  const out = [];
  let top = 1; // how many registers the program names, as `registers` in BetterBound/Space.lean
  let due = 0, loops = 0;
  const now = () => (due ? `s + ${due}` : "s");
  const settle = () => { if (due) out.push(`s += ${due};`); due = 0; };
  const widest = (x) => `if (${x} > w) w = ${x}; else if (-${x} > w) w = -${x};`;
  const put = (d, x, known) => out.push(`r${d} = ${x};`, known ? `if (r${d} > w) w = r${d};` : `if (typeof r${d} !== "object") { ${widest(`r${d}`)} }`);

  const write = (x, loop) => {
    if (x.s !== "bump" || Number(x.k)) for (const r of [x.d, x.a, x.i, x.b]) if (typeof r === "number") top = Math.max(top, r + 1);
    switch (x.s) {
      case "block": for (const y of x.list) write(y, loop); return;
      case "const": put(x.d, typeof canonical(x.n) === "bigint" ? `${x.n}n` : `${x.n}`, true); due += 1; return;
      case "copy": put(x.d, `r${x.a}`); due += 1; return;
      case "bump": {
        const k = Number(x.k), r = `r${x.d}`, by = x.up ? 1 : -1;
        if (!k) return;
        // the first and the last number on the way are the widest
        for (const part of k > 1 ? [1, k - 1] : [1]) {
          out.push(`if (typeof ${r} === "number" && ${r} < 9e15 && ${r} > -9e15) ${r} += ${by * part}; else ${r} = h.add(${r}, ${by * part}, ${now()});`, widest(r));
        }
        due += k;
        return;
      }
      case "mkvec": out.push(`t = h.make(r${x.a}, ${now()});`, `m += 1 + t.length; s += 1 + 2 * t.length; r${x.d} = t;`); return;
      case "toBits": out.push(`t = h.toBits(r${x.a}, ${now()});`, `m += 1 + t.length; s += 1 + 2 * t.length; r${x.d} = t;`); return;
      case "toNum":
        out.push(`t = h.toNumber(r${x.a}, ${now()});`, `s += 1 + 2 * r${x.a}.length;`);
        put(x.d, "t", true);
        return;
      case "len":
        out.push(`if (typeof r${x.a} !== "object") h.length(${now()});`);
        put(x.d, `r${x.a}.length`, true);
        due += 1;
        return;
      case "read": case "write":
        out.push(`if (typeof r${x.a} !== "object" || typeof r${x.i} !== "number" || r${x.i} < 0 || r${x.i} >= r${x.a}.length) h.cell(r${x.a}, r${x.i}, ${now()});`);
        if (x.s === "read") put(x.d, `r${x.a}[r${x.i}]`, true);
        else out.push(`if (r${x.b} !== 0 && r${x.b} !== 1) h.bit(r${x.b}, ${now()});`, `r${x.a}[r${x.i}] = r${x.b};`);
        due += 1;
        return;
      case "if": {
        // The machine places one branch first in its code. Leaving that branch
        // costs a jump past the other one, unless it ended with `again`.
        out.push(`if (typeof r${x.a} === "object" || typeof r${x.b} === "object") h.compare(${now()});`);
        due += 1;
        const before = due, [first, second] = x.ne ? [x.t, x.e] : [x.e, x.t];
        out.push(`if (r${x.a} !== r${x.b}) {`);
        write(first, loop); due += 1; settle();
        due = before;
        out.push("} else {");
        write(second, loop); settle();
        out.push("}");
        return;
      }
      case "fix": {
        settle();
        const label = `l${loops++}`;
        out.push(`${label}: for (;;) {`);
        write(x.b, label); settle();
        out.push("break; }");
        return;
      }
      case "again": due += 1; settle(); out.push(`if (s >= next) next = tick(s); continue ${loop};`); return;
      default: throw new Error(x.s);
    }
  };
  write(main, null);
  due += 1; // halt
  settle();
  return `"use strict"; let s = 0, w = 0, m = 0, t = null, next = tick(0)${Array.from({ length: registers - 1 }, (_, i) => `, r${i + 1} = 0`).join("")};
${out.join("\n")}
return { answer: r0, steps: s, widest: w, made: m, registers: ${top} };`;
}

// A program ready to run: prepare(...)(input, tick) gives its answer, its steps
// and its extra memory (memoryOf in BetterBound/Space.lean). It throws a
// Fault or TooLarge. In every round of a loop where the steps have reached what
// tick last returned, it calls tick(steps), which may throw to end the run.
export function prepare(main, registers) {
  const run = new Function("h", "r0", "tick", javascript(main, registers));
  return (input, tick = () => Infinity) => {
    const { answer, steps, widest, made, registers: r } = run(help, isVector(input) ? input.slice() : canonical(input), tick);
    return { answer, steps, memory: made + r * digits(widest) };
  };
}
