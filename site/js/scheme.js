// Reads a program from its Scheme text, says which rule it breaks, and measures it.
// This follows BetterBound/Reader.lean, Scheme.lean and Behaves.lean, including the
// error messages. Those files decide; scripts/site/steps.mjs compares the two.

// A text that breaks one of the language's rules. The message has the reason, `why`, and before it
// the procedure that it is in, as Lean says it. `at` is the place, [from, to], if there is one to name.
export class Refused extends Error {
  constructor(why, at, inside = "") { super(inside + why); Object.assign(this, { why, at, inside }); }
}
const refuse = (why, at) => { throw new Refused(why, at); };
// Runs `f`. A refusal in it that has no place yet gets this one.
function within(at, f, inside = "") {
  try { return f(); } catch (e) { throw e instanceof Refused ? new Refused(e.why, e.at ?? at, inside + e.inside) : e; }
}

// Everything here goes down into the text, so a text that goes too deep is refused.
const reading = (f) => {
  try { return f(); } catch (e) {
    if (e instanceof RangeError) refuse("the brackets go too deep for this page to read");
    throw e;
  }
};

/* The text as lists of words */

const show = (x) => (typeof x === "string" ? x : `(${x.map(show).join(" ")})`);

// Words, brackets and comments.
const WORDS = /;[^\n]*|[()]|[^() \t\r\n;]+/g;

// Every list knows where it starts and the places of its parts.
const listFrom = (from) => Object.assign([], { from, places: [] });
function parse(text) {
  const open = [listFrom(0)];
  const add = (x, from, to) => { open.at(-1).push(x); open.at(-1).places.push([from, to]); };
  for (const { 0: word, index } of text.matchAll(WORDS)) {
    const end = index + word.length;
    if (word[0] === ";") continue;
    if (word === "(") open.push(listFrom(index));
    else if (word !== ")") add(word, index, end);
    else if (open.length === 1) refuse("there is a ')' too many", [index, end]);
    else { const list = open.pop(); add(list, list.from, end); }
  }
  if (open.length > 1) refuse("a '(' is never closed", [open[1].from, open[1].from + 1]);
  return open[0];
}

/* Lists of words as expressions. The kinds, in `k`, are

     int n     bool b     var x      a variable is its position among the names in scope
     op o es   call f es  a procedure is its position in the program
     if c t e  e is null where there is no other branch
     bind x e b           (let* ((x e)) b)
     begin es                                                                              */

export const OPERATIONS = { "+": 2, "-": 2, "=": 2, "<": 2, "make-vector": 2, vector: null, "vector-ref": 2,
  "vector-set!": 3, "vector-length": 1, "vector->number": 1, "number->vector": 1 }; // how many arguments

// Each expression keeps its place, `at`.
function expr(procs, names, x, at) {
  const e = within(at, () => made(procs, names, x));
  e.at ??= at;
  return e;
}

function made(procs, names, x) {
  if (typeof x === "string") {
    if (x === "#t" || x === "#f") return { k: "bool", b: x === "#t" };
    if (/^-?[0-9]+$/.test(x)) return { k: "int", n: BigInt(x) };
    const i = names.indexOf(x);
    return i < 0 ? refuse(`'${x}' is not a name in scope`) : { k: "var", x: i };
  }
  const head = x[0], rest = x.slice(1), at = x.places.slice(1), all = () => rest.map((y, i) => expr(procs, names, y, at[i]));
  if (typeof head !== "string") refuse(`not an expression: ${show(x)}`);
  if (head === "if" && (rest.length === 2 || rest.length === 3)) {
    const [c, t, e = null] = all();
    return { k: "if", c, t, e };
  }
  if (head === "let*" && Array.isArray(rest[0]) && !rest[0].length) refuse("let* has to give a value to at least one name");
  if (head === "let*" && Array.isArray(rest[0])) return binds(procs, names, rest[0], rest.slice(1), at.slice(1));
  if (head === "begin") return { k: "begin", es: all() };
  const es = all(), f = procs.indexOf(head);
  if (Object.hasOwn(OPERATIONS, head)) return { k: "op", o: head, es };
  return f < 0 ? refuse(`'${head}' is not an operation, and not a procedure defined above`, x.places[0]) : { k: "call", f, es };
}

function binds(procs, names, bs, body, at) {
  const values = [], scope = [...names];
  bs.forEach((b, i) => {
    if (!(Array.isArray(b) && b.length === 2 && typeof b[0] === "string")) refuse(`let* gives a value to a name, as in (x 5), not ${show(b)}`, bs.places[i]);
    values.push([b[0], expr(procs, scope, b[1], b.places[1]), bs.places[i]]);
    scope.push(b[0]);
  });
  return values.reduceRight((b, [x, e, at]) => ({ k: "bind", x, e, b, at }), forms(procs, scope, body, at));
}

const forms = (procs, names, es, at) => (es.length === 1 ? expr(procs, names, es[0], at[0])
  : { k: "begin", es: es.map((e, i) => expr(procs, names, e, at[i])) });

/* An expression as text again, for the messages */

function text(e, procs, names) {
  const go = (x) => text(x, procs, names), list = (head, es) => `(${[head, ...es.map(go)].join(" ")})`;
  switch (e.k) {
    case "int": return String(e.n);
    case "bool": return e.b ? "#t" : "#f";
    case "var": return names[e.x];
    case "op": return list(e.o, e.es);
    case "call": return list(procs[e.f], e.es);
    case "if": return list("if", e.e ? [e.c, e.t, e.e] : [e.c, e.t]);
    case "begin": return list("begin", e.es);
    default: {
      const done = [], scope = [...names];
      let b = e;
      for (; b.k === "bind"; b = b.b) { done.push(`(${b.x} ${text(b.e, procs, scope)})`); scope.push(b.x); }
      return `(${["let*", `(${done.join(" ")})`, ...(b.k === "begin" ? b.es : [b]).map((x) => text(x, procs, scope))].join(" ")})`;
    }
  }
}

/* The rules */

// Whether an expression always gives a value, and whether it may write to a vector. `known`
// says the same about the procedures.
function gives(known, e) {
  switch (e.k) {
    case "op": return e.o !== "vector-set!";
    case "call": return known[e.f]?.value ?? true;
    case "if": return e.e !== null && gives(known, e.t) && gives(known, e.e);
    case "bind": return gives(known, e.b);
    case "begin": return e.es.length > 0 && gives(known, e.es.at(-1));
    default: return true;
  }
}
const parts = (e) => e.es || (e.k === "if" ? [e.c, e.t, ...(e.e ? [e.e] : [])] : e.k === "bind" ? [e.e, e.b] : []);
const writes = (known, e) => (e.k === "op" && e.o === "vector-set!") || (e.k === "call" && (known[e.f]?.writes ?? false))
  || parts(e).some((x) => writes(known, x));

const RESERVED = new Set([...Object.keys(OPERATIONS), "define", "if", "let*", "begin", "quote", "lambda", "set!", "let",
  "letrec", "cond", "case", "and", "or", "not", "do", "delay", "quasiquote", "unquote", "unquote-splicing", "else", "=>",
  "define-syntax", "let-syntax", "letrec-syntax", "syntax-rules", "quotient", "remainder", "eq?"]);
const validName = (s) => /^[a-z][a-z0-9-]*[?!]?$/.test(s) && s.length <= 40 && !RESERVED.has(s);
const distinct = (names) => new Set(names).size === names.length;

// Goes through an expression in procedure number `self`, and says which rule it breaks.
// `last` tells whether it is the last step of the procedure.
const check = (p, known, self, names, last, e) => within(e.at, () => checkOne(p, known, self, names, last, e));
function checkOne(p, known, self, names, last, e) {
  const procs = p.map((f) => f.name), said = (x) => text(x, procs, names);
  const part = (what, x) => {
    if (!gives(known, x)) refuse(`${said(x)} has no value, but ${what()} needs one`, x.at);
    check(p, known, self, names, false, x);
  };
  const args = () => e.es.forEach((x) => {
    part(() => said(e), x);
    if (writes(known, x)) refuse(`${said(x)} may change a vector, so it cannot stand inside ${said(e)}. Give its value a name with let* first`, x.at);
  });
  switch (e.k) {
    case "op":
      if (OPERATIONS[e.o] !== null && OPERATIONS[e.o] !== e.es.length) refuse(`${e.o} does not take ${e.es.length} arguments: ${said(e)}`);
      args();
      return;
    case "call": {
      const { name, params } = p[e.f];
      if (params.length !== e.es.length) refuse(`${name} takes ${params.length} arguments, not ${e.es.length}: ${said(e)}`);
      args();
      if (!(e.f < self || (last && e.f === self))) refuse(`a procedure may call itself only as its last step: ${said(e)}`);
      return;
    }
    case "if":
      part(() => "the test of an if", e.c);
      for (const x of e.e ? [e.t, e.e] : [e.t]) check(p, known, self, names, last, x);
      return;
    case "bind":
      part(() => `the name ${e.x}`, e.e);
      if (!validName(e.x)) refuse(`${e.x} cannot be used as a name`);
      if (names.includes(e.x) || procs.includes(e.x)) refuse(`the name ${e.x} is already taken`);
      check(p, known, self, [...names, e.x], last, e.b);
      return;
    case "begin":
      if (!e.es.length) refuse("(begin) has nothing in it");
      e.es.forEach((x, i) => check(p, known, self, names, last && i === e.es.length - 1, x));
      return;
    default:
  }
}

function checkAll(p) {
  if (!p.length) refuse("there is no program");
  const names = p.map((f) => f.name), known = [];
  if (!distinct(names)) refuse("two procedures have the same name", p.find((f, i) => names.indexOf(f.name) < i).at);
  for (const f of p) known.push({ value: gives(known, f.body), writes: writes(known, f.body) });
  p.forEach((f, i) => {
    for (const x of [f.name, ...f.params]) if (!validName(x)) refuse(`${x} cannot be used as a name`, f.at);
    if (!distinct([...names, ...f.params])) refuse(`in ${f.name}, two parameters have the same name, or one is called like a procedure`, f.at);
    within(f.at, () => check(p, known, i, f.params, true, f.body), `in ${f.name}: `);
  });
  if (!known.at(-1).value) refuse("the last procedure must always give back a value", p.at(-1).at);
}

// The first character that a program may not hold, and its place, or null.
export function odd(source) {
  const found = /(?!\r\n)[^ -~\n\t]/u.exec(source);
  return found && { character: found[0], at: [found.index, found.index + found[0].length] };
}

// A place in a text for people: its line and column, counted from 1, and where it starts and ends.
export function place(source, [from, to]) {
  const lines = source.slice(0, from).split("\n");
  return { line: lines.length, column: lines.at(-1).length + 1, from, to };
}

// Read and check a program from its text: a list of { name, params, body, at }, where `at` is the
// place of its name and parameters.
export const read = (source) => reading(() => {
  const bad = odd(source);
  if (bad) refuse(`only plain letters, digits and signs (ASCII) may be used, also in comments, and this one is not: character number ${bad.character.codePointAt(0)}`, bad.at);
  const p = [], all = parse(source);
  all.forEach((x, i) => {
    const [define, head, ...body] = Array.isArray(x) ? x : [];
    if (define !== "define" || !Array.isArray(head) || typeof head[0] !== "string") refuse(`a program is a list of (define (name parameter ...) body), not ${show(x)}`, all.places[i]);
    const [name, ...params] = head, at = x.places[1];
    params.forEach((y, k) => { if (typeof y !== "string") refuse(`not a name: ${show(y)}`, head.places[k + 1]); });
    p.push({ name, params, at, body: within(at, () => forms([...p.map((f) => f.name), name], params, body, x.places.slice(2)), `in '${name}': `) });
  });
  checkAll(p);
  return p;
});

// Expressions with spaces between them, such as "12 (+ 1 5)", each as a procedure without
// parameters. That is how inputs are written.
export const expressions = (source) => reading(() => parse(source).map((x) => {
  const p = [{ name: "input", params: [], body: expr([], [], x, null) }];
  check(p, [], 0, [], false, p[0].body);
  if (!gives([], p[0].body)) refuse(`${show(x)} has no value`);
  return p;
}));

/* A file that somebody downloaded begins with comments and with two definitions that an ordinary
   Scheme needs. The program is what comes after them. */
export function alone(file) {
  let depth = 0, start = 0, end = 0;
  for (const { 0: word, index } of file.matchAll(WORDS)) {
    if (word === "(" && !depth++) start = index;
    if (word === ")" && !--depth && /^\(define \((vector->number|number->vector) /.test(file.slice(start))) end = index + 1;
  }
  return `${file.slice(end).trim()}\n`;
}

/* Measures */

const digits = (n) => (n < 0n ? -n : n).toString(2).length;
const words = (e) => (e.k === "int" ? digits(e.n) : 1) + parts(e).reduce((sum, x) => sum + words(x), 0);
// The number of words: every name, number and operation counts one, and a number one more
// for each binary digit after its first.
export const size = (p) => reading(() => p.reduce((sum, f) => sum + 1 + f.params.length + words(f.body), 0));

const has = (e, names) => (e.k === "op" && names.includes(e.o)) || parts(e).some((x) => has(x, names));
// Those of the operations `names` that the program uses.
export const uses = (p, names) => names.filter((name) => p.some((f) => has(f.body, [name])));
