// Checks that the website counts steps exactly as the official machine does.
//
//     node scripts/site/steps.mjs write CASES.json [ANSWERS.json]
//     lake env .lake/build/bin/bb-steps CASES.json RESULTS.json
//     node scripts/site/steps.mjs check CASES.json RESULTS.json
//
// The cases are every problem's reference program, the test submissions, the
// programs of BetterBoundTests/R5RS.lean, programs made at random, and texts with
// a random mistake in them. For each run the answer, the steps and the memory have
// to be the same, or both machines have to stop with an error after the same
// steps. For each text that is not a program, the reason has to be the same.
//
// ANSWERS.json gets every reference program's answers to the inputs of its problem, as
// Scheme writes them. scripts/test-program-files.py compares them with an ordinary Scheme's.
import assert from "node:assert/strict";
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
import { read, translate, size, alone, Refused } from "../../site/js/scheme.js";
import { prepare, Fault, TooLarge } from "../../site/js/machine.js";
import { INPUTS } from "../../site/js/inputs.js";

const root = new URL("../../", import.meta.url);
const text = (path) => readFileSync(new URL(path, root), "utf8");
const FUEL = 5000; // instructions the official machine gets for a run that was cut off here

// The same numbers on every run, so that a failure can be looked into.
let seed = 20261225;
function random() {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 2 ** 32;
}
const below = (n) => Math.floor(random() * n);
const pick = (list) => list[below(list.length)];
const many = (n, f) => Array.from({ length: n }, (_, i) => f(i));

/* What the website does */

const written = (value) => (typeof value === "object" ? Array.from(value) : String(value));

// One run, or null where the official machine could not keep up: past `limit`
// steps in a run that ends, or with a very large vector.
function attempt(run, input, limit) {
  class Unfinished extends Error {}
  const result = (status, steps, memory, answer) => ({ status, steps, memory, answer });
  try {
    const r = run(input, (steps) => { if (steps >= limit) throw Object.assign(new Unfinished(), { steps }); return limit; });
    return r.steps > 2 * limit ? null : result("halted", r.steps, r.memory, written(r.answer));
  } catch (e) {
    if (e instanceof Fault) return e.steps > 2 * limit ? null : result("faulted", e.steps);
    if (e instanceof TooLarge) return null;
    if (e instanceof Unfinished) return e.steps > 2 * limit ? null : result("running", e.steps);
    throw e;
  }
}

function program(source) {
  try {
    const p = read(source), main = translate(p);
    return { bytes: size(main, Infinity), run: prepare(main, p.vars.length) };
  } catch (e) {
    if (e instanceof Refused) return { refused: e.message };
    throw e;
  }
}

/* The cases */

const cases = [], answers = {};
function add(source, inputs, limit) {
  const p = program(source);
  if (p.refused !== undefined) { cases.push({ program: source, runs: [], expected: { refused: p.refused } }); return; }
  const runs = inputs.map((input) => ({ input: written(input), result: attempt(p.run, input, limit) })).filter((r) => r.result);
  cases.push({ program: source,
    runs: runs.map(({ input, result }) => ({ input, fuel: result.status === "running" ? FUEL : result.steps + 2 })),
    expected: { bytes: p.bytes, runs: runs.map((r) => r.result) } });
}

const bits = (n) => Uint8Array.from(many(n, () => below(2)));
const ODD = [-3, -1, 0, 1, 2, 5, 12, 100, 2 ** 53 - 2, 2n ** 53n, 10n ** 30n, -(2n ** 60n),
  bits(0), Uint8Array.of(0), Uint8Array.of(1), Uint8Array.of(0, 1, 0), bits(8), bits(24), bits(53), bits(54), bits(70)];

function collect() {
  const vector = (v, open) => (typeof v === "object" ? `${open}${Array.from(v).join(" ")})` : String(v));
  const references = Object.keys(INPUTS).map((id) => [id, alone(text(`site/programs/${id}.scm`))]);
  for (const [id, source] of references) {
    // Every input where there are few, and otherwise some very small ones and some as
    // large as the official machine can run in a moment.
    const entry = INPUTS[id], { run } = program(source), inputs = entry.every?.() || [entry.read(entry.sample)];
    for (let i = 0; !entry.every && i < 16; i++) {
      for (let share = i < 4 ? 0.01 : 1; ; share /= 2) {
        const x = entry.draw(random, share);
        if (attempt(run, entry.cells(x), 30000)?.status !== "running") { inputs.push(x); break; }
      }
    }
    answers[id] = inputs.map((x) => [vector(entry.cells(x), "(vector "), vector(run(entry.cells(x)).answer, "#(")]);
    add(source, inputs.map(entry.cells), 2000000);
  }

  const inLean = (source) => [...source.matchAll(/scheme! "([^"]*)"/g)].map((m) => m[1]);
  const submissions = readdirSync(new URL("test-submissions/", root), { recursive: true }).map((f) => `test-submissions/${f}`).sort();
  const others = [...submissions, "BetterBoundTests/R5RS.lean"].flatMap((f) => (f.endsWith(".lean") ? inLean(text(f)) : f.endsWith(".scm") ? [text(f)] : []));
  assert.ok(others.length > 15);
  for (const source of [...references.map(([, s]) => s), ...others]) add(source, ODD, 10000);

  const made = many(1500, madeUp);
  // Mostly inputs of the kind the program expects: its input is n0, a number, or v0, a vector.
  for (const source of made) add(source, many(8, () => pick(random() < 0.1 ? ODD : ODD.filter((x) => (typeof x === "object") === source.startsWith("(define (made v")))), 3000);
  for (const source of [...many(1500, () => pick(made)), ...many(500, () => pick(references)[1])]) add(damaged(source), [pick(ODD)], 3000);
}

/* Programs made at random. A variable's name says what it usually holds, n a
   number and v a vector, so that many runs get far before they go wrong. */

function madeUp() {
  let made = 0;
  const name = (kind) => `${kind}${made++}`;
  const input = name(pick(["n", "v"]));
  const of = (scope, kind) => { const fit = scope.filter((x) => x[0] === kind); return random() < 0.97 && fit.length ? pick(fit) : pick(scope); };
  const small = () => pick([0, 1, 1, 1, 2, 3, 7, 200]);
  const value = (scope, kind, self) => (kind === "n"
    ? pick([() => small(), () => of(scope, "n"), () => `(+ ${self && random() < 0.7 ? self : of(scope, "n")} ${small()})`, () => `(- ${self && random() < 0.7 ? self : of(scope, "n")} ${small()})`,
      () => `(vector-ref ${of(scope, "v")} ${of(scope, "n")})`, () => `(vector-length ${of(scope, "v")})`, () => `(vector->number ${of(scope, "v")})`])()
    : pick([() => of(scope, "v"), () => `(make-vector ${of(scope, "n")} 0)`, () => `(number->vector ${of(scope, "n")})`])());
  const defined = many(2 + below(4), () => name(pick(["n", "n", "v"])));
  // A definition may use only the input, so a number to start from is often a literal.
  const first = (kind) => (input[0] === "n" ? (kind === "n" && random() < 0.5 ? small() : value([input], kind))
    : kind === "v" ? input : pick([small(), small(), `(vector-length ${input})`, `(vector->number ${input})`]));
  const defs = defined.map((x) => `(define ${x} ${first(x[0])})`);
  const globals = [input, ...defined], fns = [];
  const test = (scope) => { const t = `(= ${of(scope, "n")} ${of(scope, "n")})`; return random() < 0.5 ? t : `(not ${t})`; };
  const call = (scope, f) => `(${[f.name, ...f.params.map((x) => value(scope.filter((y) => !f.params.includes(y)), x[0]))].join(" ")})`;
  const form = (scope, depth, self) => {
    const last = self && random() < 0.5;
    const kind = depth ? pick(["set", "set", "write", "begin", "if", "if", "call"]) : pick(["set", "write", "call"]);
    if (kind === "begin") return `(begin ${forms(scope, depth - 1, self)})`;
    if (kind === "if") return `(if ${test(scope)} ${form(scope, depth - 1, self)}${random() < 0.6 ? ` ${form(scope, depth - 1, self)}` : ""})`;
    if (last) return call(scope, self);
    if (kind === "call" && fns.length) return call(scope, pick(fns));
    if (kind === "write") return `(vector-set! ${of(scope, "v")} ${of(scope, "n")} ${of(scope, "n")})`;
    const x = pick(scope);
    return `(set! ${x} ${value(scope, x[0], x[0] === "n" ? x : null)})`;
  };
  const forms = (scope, depth, self) => { const n = 1 + below(3); return many(n, (i) => form(scope, depth, i === n - 1 ? self : null)).join(" "); };
  const texts = many(below(4), () => {
    const f = { name: name("f"), params: many(below(3), () => name(pick(["n", "v"]))) };
    const body = forms([...globals, ...f.params], 3, random() < 0.7 ? f : null);
    fns.push(f);
    return `(define (${[f.name, ...f.params].join(" ")}) ${body})`;
  });
  return `(define (made ${input})\n${[...defs, ...texts, forms(globals, 2, null)].join("\n")}\n${pick(globals)})`;
}

// A text with one word taken out, put in, doubled or changed for another.
function damaged(source) {
  const t = source.match(/[()]|[^()\s]+/g), at = below(t.length);
  const word = () => pick([...t, "(", ")", "7", "x!", "Pos", "cond", "a-name-that-is-longer-than-forty-characters", "set!", "define", "begin", "-1", "; the rest\n"]);
  t.splice(at, below(2), ...many(1 + below(2), () => (random() < 0.3 ? t[at] : word())).slice(random() < 0.3 ? 1 : 0));
  return t.join(" ");
}

/* The comparison */

function check(cases, results) {
  assert.equal(results.length, cases.length);
  const seen = { halted: 0, faulted: 0, running: 0, refused: 0 };
  let steps = 0;
  cases.forEach(({ program, runs, expected }, i) => {
    const official = results[i], what = (k) => `${program}\n${k === undefined ? "" : `on ${JSON.stringify(runs[k].input)}`}`;
    if (expected.refused !== undefined || official.refused !== undefined) {
      assert.equal(expected.refused, official.refused, what());
      seen.refused++;
      return;
    }
    assert.equal(expected.bytes, official.bytes, what());
    expected.runs.forEach((mine, k) => {
      const theirs = official.runs[k];
      seen[mine.status]++;
      // A run that was cut off here goes on there, or ends later than it was cut off.
      if (mine.status === "running") assert.ok(theirs.status === "running" || theirs.steps >= mine.steps, what(k));
      else assert.equal(mine.status, theirs.status, what(k));
      if (mine.status !== "running") { assert.equal(mine.steps, theirs.steps, what(k)); steps += mine.steps; }
      if (mine.status === "halted") assert.deepEqual([mine.answer, mine.memory], [theirs.answer, theirs.memory], what(k));
    });
  });
  for (const [status, n] of Object.entries(seen)) assert.ok(n > 200, `too few cases: ${status} ${n}`);
  console.log(`the website and the official machine agree on ${cases.length} programs: ${seen.halted} runs with an answer, `
    + `${seen.faulted} with an error, ${seen.running} cut off, ${seen.refused} texts refused; ${steps.toLocaleString("en-US")} steps in all`);
}

const [mode, casesFile, other] = process.argv.slice(2);
if (mode === "write" && casesFile) {
  collect();
  writeFileSync(casesFile, JSON.stringify(cases));
  if (other) writeFileSync(other, JSON.stringify(answers));
  console.log(`${cases.length} programs written`);
} else if (mode === "check" && other) {
  check(JSON.parse(readFileSync(casesFile)), JSON.parse(readFileSync(other)));
} else {
  console.error("usage: steps.mjs write CASES.json [ANSWERS.json] | check CASES.json RESULTS.json");
  process.exit(2);
}
