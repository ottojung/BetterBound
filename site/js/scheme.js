// Reads a program from its Scheme text and translates it into statements whose
// steps the machine counts. This follows BetterBound/SchemeSyntax.lean,
// Scheme.lean, Lang.lean and Encoding.lean, including the error messages. Those
// files decide; CI compares the two (scripts/site/steps.mjs).

// A program that breaks one of the language's rules, with the reason.
export class Refused extends Error {}
const refuse = (why) => { throw new Refused(why); };

/* The text as lists of words */

const show = (x) => (typeof x === "string" ? x : `(${x.map(show).join(" ")})`);

function parse(text) {
  const open = [[]];
  for (const [token] of text.replace(/;[^\n]*/g, " ").matchAll(/[()]|[^() \t\r\n]+/g)) {
    if (token === "(") open.push([]);
    else if (token !== ")") open.at(-1).push(token);
    else if (open.length === 1) refuse("there is a ')' too many");
    else { const list = open.pop(); open.at(-1).push(list); }
  }
  if (open.length > 1) refuse("a '(' is never closed");
  return open[0];
}

// The two definitions at the top of a downloaded program file. They are what
// vector->number and number->vector mean in R5RS, not part of the program.
const PRELUDE = parse(`
(define (vector->number v)
  (let loop ((i (- (vector-length v) 1)) (n 0))
    (if (< i 0) n (loop (- i 1) (+ (* 2 n) (vector-ref v i))))))
(define (number->vector n)
  (if (< n 0)
      (vector-ref (vector) 0)
      (let ((v (make-vector (let count ((m n) (k 0))
                               (if (= m 0) k (count (quotient m 2) (+ k 1)))) 0)))
        (let fill ((m n) (i 0))
          (if (= m 0) v
              (begin (vector-set! v i (remainder m 2)) (fill (quotient m 2) (+ i 1))))))))`).map(show);

/* Lists of words as a program. A variable is its position in `vars`, which is
   also its register; the input is variable 0. */

const RESERVED = new Set(["define", "set!", "if", "begin", "not", "lambda", "let", "let*", "letrec", "do",
  "cond", "case", "and", "or", "else", "quote", "quasiquote", "unquote",
  "unquote-splicing", "delay", "define-syntax", "let-syntax", "letrec-syntax",
  "syntax-rules", "make-vector", "vector-ref", "vector-set!", "vector-length",
  "vector", "vector?", "vector-fill!", "vector->list", "list->vector",
  "vector->number", "number->vector", "+", "-", "*", "/", "=", "<", ">", "<=",
  ">=", "quotient", "remainder", "modulo", "abs", "min", "max", "zero?",
  "number?", "integer?", "eq?", "eqv?", "equal?", "list", "car", "cdr", "cons",
  "null?", "pair?", "length", "append", "reverse", "display", "write", "newline",
  "error", "apply", "map", "for-each", "call-with-current-continuation",
  "values", "call-with-values", "dynamic-wind", "eval", "exit", "load"]);
const validName = (s) => /^[a-z][a-z0-9-]*[?!]?$/.test(s) && s.length <= 40 && !RESERVED.has(s);

const isNum = (s) => typeof s === "string" && /^[0-9]+$/.test(s);
const isList = (x, head, length) => Array.isArray(x) && x[0] === head && x.length === length && x.every((y) => typeof y === "string");

function variable(p, scope, s) {
  const i = p.vars.indexOf(s);
  if (i < 0) refuse(`'${s}' is not a defined variable`);
  if (!scope.includes(i)) refuse(`'${s}' cannot be used here: it is a parameter of another procedure`);
  return i;
}

function literal(s) {
  if (!isNum(s)) refuse(`'${s}' should be a number written with digits`);
  return BigInt(s);
}

function move(s) {
  const k = literal(s);
  if (!k) refuse(`adding or subtracting ${s} does nothing, so leave it out`);
  return k;
}

function expr(p, scope, x) {
  const v = (s) => variable(p, scope, s);
  if (typeof x === "string") return isNum(x) ? { e: "lit", n: literal(x), reads: [] } : { e: "var", x: v(x) };
  if (isList(x, "+", 3)) return { e: "add", x: v(x[1]), k: move(x[2]) };
  if (isList(x, "-", 3)) return { e: "sub", x: v(x[1]), k: move(x[2]) };
  if (isList(x, "make-vector", 3) && x[2] === "0") return { e: "mkvec", x: v(x[1]) };
  if (isList(x, "vector-ref", 3)) return { e: "read", x: v(x[1]), i: v(x[2]) };
  if (isList(x, "vector-length", 2)) return { e: "len", x: v(x[1]) };
  if (isList(x, "vector->number", 2)) return { e: "toNum", x: v(x[1]) };
  if (isList(x, "number->vector", 2)) return { e: "toBits", x: v(x[1]) };
  return refuse(`not a value this language has: ${show(x)}. A value is a number, a variable, (+ x k), (- x k), `
    + "(make-vector n 0), (vector-ref v i), (vector-length v), (vector->number v) or (number->vector n), "
    + "where every argument is a variable except the k and the 0");
}
const reads = (e) => [e.x, e.i].filter((x) => x !== undefined);

function test(p, scope, x) {
  if (isList(x, "=", 3)) return { ne: false, a: variable(p, scope, x[1]), b: variable(p, scope, x[2]) };
  if (Array.isArray(x) && x.length === 2 && x[0] === "not" && isList(x[1], "=", 3)) return { ...test(p, scope, x[1]), ne: true };
  return refuse(`not a test this language has: ${show(x)}. A test is (= a b) or (not (= a b)) of two variables`);
}

function form(p, scope, x) {
  if (Array.isArray(x) && typeof x[0] === "string") {
    const [head, ...rest] = x, v = (s) => variable(p, scope, s);
    if (head === "set!" && rest.length === 2 && typeof rest[0] === "string") return { f: "set", x: v(rest[0]), e: expr(p, scope, rest[1]) };
    if (isList(x, "vector-set!", 4)) return { f: "write", v: v(x[1]), i: v(x[2]), b: v(x[3]) };
    if (head === "begin") {
      const forms = rest.map((y) => form(p, scope, y));
      return forms.length ? { f: "begin", forms } : refuse("(begin) needs at least one form inside");
    }
    if (head === "if" && (rest.length === 2 || rest.length === 3)) {
      return { f: "if", c: test(p, scope, rest[0]), t: form(p, scope, rest[1]), e: rest[2] === undefined ? null : form(p, scope, rest[2]) };
    }
    const i = p.fns.findIndex((f) => f.name === head);
    if (i >= 0) return { f: "call", i, args: rest.map((y) => expr(p, scope, y)) };
    refuse(`'${head}' is not a procedure defined before this point`);
  }
  return refuse(`not a form this language has: ${show(x)}`);
}

// Whether a form keeps the rules on calls. In tail position of procedure
// `self`, it may call that procedure too.
function callsOk(p, x, self, tail) {
  switch (x.f) {
    case "begin": return x.forms.every((y, i) => callsOk(p, y, self, tail && i === x.forms.length - 1));
    case "if": return callsOk(p, x.t, self, tail) && (!x.e || callsOk(p, x.e, self, tail));
    case "call": {
      const { params } = p.fns[x.i];
      return (x.i < self || (tail && x.i === self)) && x.args.length === params.length
        && x.args.every((a, k) => reads(a).every((y) => !params.slice(0, k).includes(y)));
    }
    default: return true;
  }
}

function program(x) {
  if (!(Array.isArray(x) && x[0] === "define" && Array.isArray(x[1]) && x[1].length === 2 && x[1].every((y) => typeof y === "string"))) {
    refuse("a program is one (define (name input) ...)");
  }
  const [name, input] = x[1], items = x.slice(2);
  const p = { name, vars: [input], defs: [], fns: [], body: [], result: 0 };
  let at = 0;
  for (; at < items.length; at++) {
    const item = items[at];
    if (!Array.isArray(item) || item[0] !== "define") break;
    if (item.length === 3 && typeof item[1] === "string") {
      if (p.fns.length) refuse(`define '${item[1]}' before the procedures, so its value is ready`);
      let e;
      try { e = expr(p, [0], item[2]); } catch (err) {
        if (!(err instanceof Refused)) throw err;
        refuse(`the value of '${item[1]}' may only use the input '${input}': R5RS defines these together, so they cannot use each other`);
      }
      p.defs.push({ x: p.vars.push(item[1]) - 1, e });
    } else if (item.length >= 2 && Array.isArray(item[1]) && typeof item[1][0] === "string") {
      const [f, ...names] = item[1];
      const params = names.map((y) => (typeof y === "string" ? p.vars.push(y) - 1 : refuse(`the parameters of '${f}' must be names`)));
      const fn = { name: f, params, forms: [] };
      p.fns.push(fn);
      const scope = [0, ...p.defs.map((d) => d.x), ...params];
      fn.forms = item.slice(2).map((y) => form(p, scope, y));
      if (!fn.forms.length) refuse(`'${f}' needs at least one form in its body`);
    } else break;
  }
  const rest = items.slice(at), result = rest.pop(), scope = [0, ...p.defs.map((d) => d.x)];
  if (typeof result !== "string") refuse("the program must end with the name of the variable that holds the answer");
  p.body = rest.map((y) => form(p, scope, y));
  p.result = variable(p, scope, result);

  const names = [name, ...p.vars, ...p.fns.map((f) => f.name)];
  for (const n of names) {
    if (!validName(n)) refuse(`'${n}' cannot be a name here: names are lowercase letters, digits and '-', start with a letter, may end in '?' or '!', and are not names R5RS or the prelude already use`);
  }
  if (new Set(names).size < names.length) refuse("every variable and procedure needs its own name");
  p.fns.forEach((f, i) => {
    if (!callsOk(p, { f: "begin", forms: f.forms }, i, true)) {
      refuse(`'${f.name}' breaks a rule: a procedure calls only procedures defined before it, calls itself only as the last step of a branch (a tail call, which needs no stack), and a call gives one argument per parameter, where no argument uses a parameter that the same call sets before it`);
    }
  });
  if (!p.body.every((y) => callsOk(p, y, p.fns.length, false))) {
    refuse("the body breaks a rule: a call gives one argument per parameter, where no argument uses a parameter that the same call sets before it");
  }
  return p;
}

// Read and check a program from its text.
export function read(text) {
  try {
    const found = parse(text), own = found.filter((x) => !PRELUDE.includes(show(x)));
    if (own.length !== 1) refuse("the text must hold exactly one (define (name input) ...)");
    return program(own[0]);
  } catch (e) {
    if (e instanceof RangeError) refuse("the program is nested too deeply for this page to read");
    throw e;
  }
}

// The program alone, out of a program file that starts with comments and the prelude.
export const alone = (file) => file.slice(file.lastIndexOf("\n(define (") + 1).trimEnd() + "\n";

/* The program as statements: single instructions, `block`, `if`, `fix` (a
   procedure that calls itself) and `again` (such a call). A procedure's
   statement is put in place wherever it is called. */

const block = (list) => ({ s: "block", list });

function store(x, e) {
  switch (e.e) {
    case "lit": return { s: "const", d: x, n: e.n };
    case "var": return { s: "copy", d: x, a: e.x };
    case "add": case "sub": {
      const bump = { s: "bump", d: x, k: e.k, up: e.e === "add" };
      return x === e.x ? bump : block([{ s: "copy", d: x, a: e.x }, bump]);
    }
    case "read": return { s: "read", d: x, a: e.x, i: e.i };
    default: return { s: e.e, d: x, a: e.x };
  }
}

function statement(p, env, x, self) {
  switch (x.f) {
    case "set": return store(x.x, x.e);
    case "write": return { s: "write", a: x.v, i: x.i, b: x.b };
    case "begin": return block(x.forms.map((y) => statement(p, env, y, self)));
    case "if": return { s: "if", ...x.c, t: statement(p, env, x.t, self), e: x.e ? statement(p, env, x.e, self) : block([]) };
    default: return block([...x.args.map((a, k) => store(p.fns[x.i].params[k], a)), x.i === self ? { s: "again" } : env[x.i]]);
  }
}

const calls = (x, i) => (x.f === "begin" ? x.forms.some((y) => calls(y, i))
  : x.f === "if" ? calls(x.t, i) || (x.e !== null && calls(x.e, i)) : x.f === "call" && x.i === i);

export function translate(p) {
  const env = [];
  p.fns.forEach((f, i) => {
    const s = block(f.forms.map((y) => statement(p, env, y, i)));
    env.push(f.forms.some((y) => calls(y, i)) ? { s: "fix", b: s } : s);
  });
  return block([...p.defs.map((d) => store(d.x, d.e)), ...p.body.map((y) => statement(p, env, y, -1)),
    ...(p.result === 0 ? [] : [{ s: "copy", d: 0, a: p.result }])]);
}

// Whether a program makes a vector or does something else a problem may forbid.
const NAMES = { mkvec: "make-vector", toBits: "number->vector" };
export function uses(s, names) {
  switch (s.s) {
    case "block": return s.list.some((x) => uses(x, names));
    case "if": return uses(s.t, names) || uses(s.e, names);
    case "fix": return uses(s.b, names);
    default: return names.includes(NAMES[s.s]);
  }
}

/* The size of the machine code, for the limit on a program's length */

// The number of instructions. A procedure called in many places is counted once.
function length(s, seen = new Map()) {
  if (seen.has(s)) return seen.get(s);
  const n = s.s === "block" ? s.list.reduce((sum, x) => sum + length(x, seen), 0)
    : s.s === "if" ? length(s.t, seen) + length(s.e, seen) + 2
      : s.s === "fix" ? length(s.b, seen) : s.s === "bump" ? Number(s.k) : 1;
  seen.set(s, n);
  return n;
}

// The bytes of a number written 7 bits to a byte.
const bytes = (n) => { let k = 1; for (let m = BigInt(n) >> 7n; m > 0n; m >>= 7n) k++; return k; };

// The number of bytes of the whole program's machine code, `halt` included. Past
// `most` it stops counting and gives Infinity, because a short text can stand
// for more code than fits in memory.
export function size(main, most) {
  const len = new Map();
  if (length(main, len) >= most) return Infinity;
  const at = (s, o, top) => {
    switch (s.s) {
      case "block": { let sum = 0; for (const x of s.list) { sum += at(x, o, top); o += len.get(x); } return sum; }
      case "if": {
        const [first, second] = s.ne ? [s.t, s.e] : [s.e, s.t], n = len.get(first);
        return 1 + bytes(s.a) + bytes(s.b) + bytes(o + n + 2) + at(first, o + 1, top)
          + 1 + bytes(o + n + len.get(second) + 2) + at(second, o + n + 2, top);
      }
      case "fix": return at(s.b, o, o);
      case "again": return 1 + bytes(top);
      case "bump": return Number(s.k) * (1 + bytes(s.d));
      case "const": return 1 + bytes(s.d) + bytes(s.n);
      default: return 1 + [s.d, s.a, s.i, s.b].reduce((sum, r) => (r === undefined ? sum : sum + bytes(r)), 0);
    }
  };
  const total = at(main, 0, 0) + 1;
  return total > most ? Infinity : total;
}
