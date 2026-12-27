// Checks the website's arithmetic and its ranking. Run: node scripts/site/test.mjs
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readdirSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { cmp, sub, ratio, lowest, short, percent, axisLabel } from "../../site/js/num.js";
import { standings, holder, first, board } from "../../site/js/board.js";
import { tape } from "../../site/js/tape.js";
import { at, meter, DONE, EVENTS, LENGTH } from "../../site/js/meter.js";
import { steps } from "../../site/js/steps.js";
import { home as front, problem as problemPage, submission as submissionPage, KINDS } from "../../site/js/views.js";
import { how, submit as submitPage, EXAMPLES } from "../../site/js/guide.js";
import { proofFor } from "../../site/js/proof.js";
import { support } from "../../site/js/support.js";
import { rules } from "../../site/js/rules.js";
import { queue, line } from "../../site/js/queue.js";
import { agents as agentsPage } from "../../site/js/agents.js";
import { catalog as list_, entries, filters, results, topics, select, parse, address, WINS } from "../../site/js/catalog.js";
import { esc } from "../../site/js/text.js";
import { to, toProblem } from "../../site/js/address.js";
import { inputs, Misread, how as kinds, readInputs, write } from "../../site/js/inputs.js";
import { alone, read as program, expressions, place, size, Refused } from "../../site/js/scheme.js";
import { prepare, text, same } from "../../site/js/run.js";
import { attempt } from "../../site/js/attempt.js";
import * as tryit from "../../site/js/tryit.js";
import { scheme, lean } from "../../site/js/paint.js";

const { outcome } = tryit, root = new URL("../../", import.meta.url);

// Exact comparisons, also where floating point cannot tell numbers apart.
assert.equal(cmp("15/2", "30/4"), 0);
assert.equal(cmp("100000000000000000001", "100000000000000000000"), 1);
assert.equal(cmp(sub("8", "15/2"), "1/2"), 0);
assert.equal(ratio("1" + "0".repeat(400), "4" + "0".repeat(400)), 0.25);
assert.deepEqual([lowest("15728/128"), lowest("7")], [{ n: 983n, d: 8n }, { n: 7n, d: 1n }]);

// Short forms, and whether they are exact.
for (const [s, text, exact] of [
  ["0", "0", true], ["1234567", "1,234,567", true], ["15/2", "7.5", true],
  ["1/3", "0.3333", false], ["2000/3", "666.67", false], ["1/1000000", "1 × 10⁻⁶", true],
  ["1" + "0".repeat(80), "1 × 10⁸⁰", true], [`${"3".repeat(500)}/${"4".repeat(500)}`, "0.75", true], [`${"7".repeat(500)}1/${"3".repeat(500)}`, "23.33", false],
]) assert.deepEqual(short(s), { text, exact });

assert.deepEqual([0, 2.5, 20000, 1500000, 3e8, 2e9].map(axisLabel), ["0", "2.5", "20,000", "1.5M", "300M", "2B"]);

// Gains in percent: never rounded to nothing or to everything.
for (const [before, after, text] of [
  ["10", "8", "20%"], ["8", "15/2", "6.3%"], ["310155014", "156101014", "49.7%"], ["156101014", "400103", "99.7%"],
  ["1000", "999", "0.1%"], ["10000", "9999", "0.01%"], ["1000000", "999999", "under 0.01%"], ["7", "7", "0%"], ["7", "0", "100%"],
  ["1000", "1", "99.9%"], ["10000", "4", "99.96%"], ["1000000", "4", "99.9996%"], ["1" + "0".repeat(80), "1", "over 99.9999%"],
]) assert.equal(percent(before, after), text, `${before} to ${after}`);

// Conformance cases 8 to 11: Alice 2, Carol 1/2, Bob nothing, Dave 3/2.
const s = (id, account, recordBefore, recordAfter, points, bound = recordAfter) =>
  ({ id, account, recordBefore, recordAfter, points, bound, recordedAt: "2026-12-23T00:00:00Z" });
const ledger = {
  initialRecord: "10", record: "6", issued: "4",
  submissions: [s("a", "alice", "10", "8", "2"), s("c", "carol", "8", "15/2", "1/2"),
    s("b", "bob", "15/2", "15/2", "0"), s("d", "dave", "15/2", "7", "1/2"), s("e", "dave", "7", "6", "1"),
    s("f", "bob", "6", "6", "0", "9")],
  balances: [{ account: "alice", points: "2" },
    { account: "carol", points: "1/2" }, { account: "dave", points: "3/2" }],
};
assert.deepEqual(standings(ledger).map((r) => [r.rank, r.account]), [[1, "dave"], [2, "carol"], [3, "alice"]]);
assert.equal(holder(ledger).id, "e");
// The record holder leads, however many points somebody else has.
const anna = { initialRecord: "1000", record: "4", submissions: [s("a", "zed", "1000", "5", "995"), s("b", "anna", "5", "4", "1")],
  balances: [{ account: "zed", points: "995" }, { account: "anna", points: "1" }] };
assert.deepEqual(standings(anna).map((r) => r.account), ["anna", "zed"]);
assert.match(board(anna), /class="first"[^]*anna[^]*>1 point<[^]*zed[^]*995 points/);

// Names are data, never markup. A tooltip's text is escaped once more as an
// attribute, and the page puts the decoded text into the tooltip as HTML.
const tips = (html) => [...html.matchAll(/data-tip="([^"]*)"/g)].map(([, t]) =>
  t.replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"').replace(/&#39;/g, "'").replace(/&amp;/g, "&")).join("\n");
const drawn = (l) => { const p = { id: "p", title: "t" }, html = board(l) + tape(p, l) + steps(p, l); return html + tips(html); };
const evil = { ...ledger, balances: [{ account: "<img>", points: "1" }], submissions: [s("a", "<img>", "10", "9", "1")] };
assert.ok(!drawn(evil).includes("<img>") && tips(tape({ id: "p", title: "t" }, evil)).includes("&lt;img&gt;"));

const evilAgent = { ...evil, submissions: [{ ...evil.submissions[0], agent: "<img>", model: "<img>" }] };
assert.ok(!drawn(evilAgent).includes("<img>"));

// The board shows the agent, the model and the percent of an account's last cut.
const named = { ...ledger, submissions: ledger.submissions.map((x) => (x.id === "e" ? { ...x, agent: "Claude Code", model: "Claude Opus 5" } : { ...x, agent: null, model: null })) };
assert.equal(board(named).match(/with Claude Code, Claude Opus 5</g).length, 1);
assert.ok(board(named).includes("2 records, the last one 14.3% lower</small>") && !board(ledger).includes("with "));

// Every problem is represented the same way: the registry gives each the same
// fields, and the hand-written words give each the same fields, every one filled.
// Only the front page's choice of examples (featured, first) singles problems out.
const read = (path) => readFileSync(new URL(path, root), "utf8");
const problems = JSON.parse(read("site/problems.json")), words = JSON.parse(read("site/words.json"));
const FIELDS = ["budget", "forbids", "id", "inputsRun", "maxSize", "module", "problemConst", "sample", "severalAnswers", "summary", "title"];
const WORDS = ["by", "examples", "featured", "first", "hint", "likely", "plain", "rules", "start", "topic", "win"];
for (const p of problems) assert.deepEqual(Object.keys(p).sort(), FIELDS, `${p.id}: the registry's fields`);
assert.deepEqual(Object.keys(words).sort(), problems.map((p) => p.id).sort(), "words for exactly the registry's problems");
for (const [id, w] of Object.entries(words)) {
  assert.deepEqual(Object.keys(w).sort(), WORDS, `${id}: the words' fields`);
  for (const k of ["by", "topic", "plain", "likely", "hint"]) assert.ok(typeof w[k] === "string" && w[k], `${id}: ${k}`);
  assert.equal(typeof w.start, "string", id); // empty until the board has a program to describe
  assert.ok(w.win in WINS && typeof w.featured === "boolean" && typeof w.first === "boolean", id);
  assert.ok(w.examples.length && w.rules.every((r) => r.name && r.text), id);
}
// A closed problem keeps the same fields, and its name is never used again.
const CLOSED = ["closedAt", "commit", "id", "next", "problem", "why", "words"], shut = JSON.parse(read("site/closed.json"));
for (const c of shut) {
  assert.deepEqual([Object.keys(c).sort(), Object.keys(c.problem).sort(), Object.keys(c.words).sort()], [CLOSED, FIELDS, WORDS], `${c.id}: a closed problem's fields`);
  assert.ok(c.id === c.problem.id && c.why && /^[0-9a-f]{40}$/.test(c.commit) && /^\d{4}-\d\d-\d\d$/.test(c.closedAt), c.id);
  assert.ok(!problems.some((p) => p.id === c.id) && shut.filter((x) => x.id === c.id).length === 1, `${c.id} is closed and cannot be opened again`);
  assert.ok(c.next === null || [...problems, ...shut].some((p) => p.id === c.next && p.id !== c.id), `${c.id}: the problem it goes on as`);
}
for (const win of ["program", "proof"]) assert.equal(Object.values(words).filter((w) => w.featured && w.win === win).length, 1, `one front page example of ${win}`);

// What takes a while is tried on the newest problems, which come last, and on some of the
// others, so that this takes as long with thousands of them.
const sampled = problems.length <= 100 ? [] : Array.from({ length: 48 }, () => problems[Math.floor(Math.random() * (problems.length - 50))]);
const some = problems.length <= 100 ? problems : [...new Set([...problems.slice(0, 2), ...sampled, ...problems.slice(-50)])];
if (sampled.length) console.log(`tried at random: ${sampled.map((p) => p.id).join(" ")}`);

// The problems that the tests below name.
const TRIED = ["contains-one", "count-ones", "edit-distance", "erdos-straus", "goldbach", "greatest-common-divisor", "grid-product", "josephus", "look-up", "multiply", "palindrome", "prime",
  "reach", "repeated-number", "repeated-number-in-place", "sort-bytes", "three-friends", "three-in-a-row", "three-sat"];

// Every problem can be tried out: it has the same fields, its inputs can be
// written and read back, and those drawn at random are inputs of the problem.
assert.deepEqual(readdirSync(new URL("site/inputs/", root)).sort(), problems.map((p) => `${p.id}.js`).sort(), "site/inputs has exactly the registry's problems");
const INPUTS = Object.fromEntries(await Promise.all([...new Set([...some, ...problems.filter((p) => TRIED.includes(p.id))])].map(async (p) => [p.id, await inputs(p.id)])));
for (const p of some) {
  const entry = INPUTS[p.id];
  assert.equal(entry.every ? new Set(entry.every().map(write)).size : 0, p.inputsRun, `${p.id}: the inputs that are run`);
  assert.deepEqual(Object.keys(entry).sort(), ["also", "draw", "every", "takes"], `${p.id}: the fields of its inputs`);
  assert.ok(/^(an?|two|three) /.test(kinds(entry)), `${p.id}: ${kinds(entry)}`);
  for (const wrong of ["", "?", "(vector", "yes", "1 2 3 4", "#t #t #t #t", "(vector 1 (vector))", "(= 1)", "(vector-ref (vector) 0)"]) assert.throws(() => readInputs(entry, p.sample, wrong), Misread, `${p.id}: ${wrong}`);
  assert.equal(write(readInputs(entry, p.sample, p.sample)), p.sample, `${p.id}: its sample`);
  for (let i = 0; i < 100; i++) {
    const args = entry.draw(Math.random, i < 50 ? 0.01 : 0.1);
    assert.ok(same(readInputs(entry, p.sample, write(args)), args), `${p.id}: ${write(args)}`);
  }
}
const wrote = (id, source) => { try { return write(readInputs(INPUTS[id], problems.find((p) => p.id === id).sample, source)); } catch (e) { assert.ok(e instanceof Misread, e); return e.message; } };
for (const [id, source, expected] of [
  ["greatest-common-divisor", "12 (+ 1 5)", "12 6"],
  ["greatest-common-divisor", " 12\n6 ; two numbers", "12 6"],
  ["sort-bytes", "(let* ((n 3)) (vector n (+ n n) (- n 1)))", "(vector 3 6 2)"],
  ["greatest-common-divisor", "12", /^This problem has two inputs, and you wrote one\. Write two whole numbers from 0 to 65,535, like this: /],
  ["greatest-common-divisor", "12 70000", /^Write two whole numbers from 0 to 65,535, like this/],
  ["sort-bytes", "(vector 1 2", /^This input cannot be read: a '\(' is never closed\. Write a vector of whole numbers from 0 to 255, like this: \(vector/],
  ["sort-bytes", "200, 3, 77", /cannot be read: '200,' is not a value\. Values are numbers, #t, #f and vectors\. Write/],
  ["sort-bytes", "(200 3 77)", /cannot be read: '200' is not an operation\. Write/],
  ["sort-bytes", "(vector (- 1 2))", /^Write a vector of whole numbers from 0 to 255/],
  ["sort-bytes", "(vector (vector-ref (vector 1) 1))", /^This input stops with an error\. It looks for cell 1 of a vector with 1 cell\. /],
  ["sort-bytes", "(let* ((v (vector 0))) (vector-set! v 0 v) v)", /too large for this page/],
  ["look-up", "5 (vector 9 2)", /smallest first/],
  ["palindrome", "(vector #t)", /an even number/],
  ["reach", "2 (vector (vector 0 2))", /With 2 towns, the last of them is number 1/],
  ["reach", "2 (vector (vector 1 0) (vector 0 1))", /each pair once.*in order/],
  ["three-friends", "2 (vector (vector 1 0))", /smaller number of each pair first/],
  ["grid-product", "(vector (vector #t)) (vector)", /same size/],
  ["edit-distance", "(vector 0) (vector 1 1 1)", /too different/],
]) { if (typeof expected === "string") assert.equal(wrote(id, source), expected); else assert.match(wrote(id, source), expected); }

// The language: what the site says about its prices holds, and a program that breaks a rule is
// refused with the reason. scripts/site/steps.mjs compares many more with Lean.
for (const [source, names, , steps] of EXAMPLES) {
  const keys = Object.keys(names), p = program(`(define (foo x y z) 0)\n(define (main ${keys.join(" ")}) ${source})`);
  assert.equal(String(prepare(p)(Object.values(names)).steps), steps.split(" ")[0], source);
}
for (const [source, why] of [
  ["", /there is no program/], ["(define (f x) x", /never closed/], ["(define (f x) x))", /too many/], ["(f x)", /a program is a list of/],
  ["(define (f x) y)", /'y' is not a name in scope/], ["(define (f x) (g x))", /'g' is not an operation, and not a procedure defined above/],
  ["(define (f x) (+ (f x) 1))", /may call itself only as its last step/], ["(define (f x) (+ 1 (if x 1)))", /has no value/],
  ["(define (f v) (vector (begin (vector-set! v 0 1) 2)))", /may change a vector, so it cannot stand inside.*let\*/], ["(define (f x) (vector-set! x 0 1))", /must always give back a value/],
  ["(define (f x) (let* ((x 1)) x))", /already taken/], ["(define (f x) (set! x 1) x)", /set!/], ["(define (f X) X)", /X cannot be used as a name/],
  [`(define (f x) ${"(+ 1 ".repeat(100000)}1${")".repeat(100000)})`, /too deep/],
]) assert.throws(() => program(source), (e) => e instanceof Refused && why.test(e.message), source.slice(0, 80));
// It says where the mistake is.
for (const [source, piece] of [["(define (f x)\n  (if x\n    y\n    y))", "y"], ["; (\n(define (f x) (g (h x)))", "h"], ["(define (f x) (+ 1 (begin\r\n x (if x 1))))", "(begin\r\n x (if x 1))"],
  ["(define (f x) (let* ((a 1)\n (x 2)) x))", "(x 2)"], ["(define (f x) (let* ((a 1) b) x))", "b"], ["(define (f x) (+ (f 0) 1))", "(f 0)"], ["(define (f x) x))", ")"], ["(define (f x) x)\n(define (g x) (+ x 1)\n", "("],
  ["(define (f x) x) (define (f y) y)", "(f y)"], ["(define (f x) x)\nf", "f"], ["(define (f x) (vector-set! x 0 1))", "(f x)"], ["(define (f x) ( ))", "( )"], ["(define (f x)\r\n é)", "é"]]) {
  assert.throws(() => program(source), (e) => source.slice(...e.at) === piece && (piece === "h" ? e.at[0] === source.indexOf("(h") + 1 : true), source);
}
assert.deepEqual(place("(a\n  b)", [5, 6]), { line: 2, column: 3, from: 5, to: 6 });
assert.equal(size(program("(define (f x) (+ x 1000))")), 2 + 1 + 1 + 10);
assert.throws(() => expressions(")"), Refused);
{
  const said = (source, ...args) => { try { const { answer, steps } = prepare(program(source))(args); return `${text(answer)} in ${steps}`; } catch (e) { return e.message; } };
  // Large numbers are exact, vectors are shared, and a long loop needs no stack.
  assert.equal(said("(define (f n x) (if (= n 0) x (f (- n 1) (+ x x))))", 100, 1).split(" ")[0], String(2n ** 100n));
  assert.equal(said("(define (f v) (let* ((w (vector v v))) (vector-set! (vector-ref w 0) 0 7) (vector-ref w 1)))", [1, 2]), "(vector 7 2) in 11");
  assert.match(said("(define (f n) (if (= n 0) #t (f (- n 1))))", 1e6), /^#t in /);
  // Calls are free, and still a run that never ends can be cut off.
  let looks = 0;
  assert.throws(() => prepare(program("(define (g) (g)) (define (f x) (g))"))([1], () => { if (++looks > 3) throw new Error("cut off"); }), /cut off/);
  const given = [1];
  said("(define (f v) (vector-set! v 0 2) v)", given);
  assert.deepEqual(given, [1], "a run leaves the inputs as they are");
  for (const [source, why] of [["(define (f n) (vector-ref (vector 1 2) n))", /cell 5 of a vector with 2 cells/], ["(define (f n) (+ n #t))", /uses \+ on #t, which is not a number/],
    ["(define (f n) (make-vector (- 0 n) 0))", /length -5/], ["(define (f n) (number->vector (- 0 n)))", /below 0/], ["(define (f n) (vector->number (vector n)))", /has to be|have to be #t or #f/],
    ["(define (f n) (make-vector 99999999999 n))", /too large/],
    ["(define (f n) (let* ((v (vector n))) (vector-set! v 0 v) v))", /in one another/]]) assert.match(said(source, 5), why, source);
}

// One press of Run, with the program that a board started with to compare with. These boards are
// copies of real ones; test-boards.mjs looks at them, and at others as they are now.
const ledgerOf = (id) => JSON.parse(read(`test-data/problems/${id}/ledger.json`));
const r5rs = (id) => read(`test-data/submissions/${id}/${first(ledgerOf(id)).id}/r5rs.scm`);
const file = (id) => alone(r5rs(id)), fact = (id) => problems.find((p) => p.id === id);
const press = (id, source, input, extra, proved = file(id)) => attempt({ facts: { ...fact(id), ...extra }, entry: INPUTS[id], program: source, proved, input, draws: 20, patience: 1000 }, () => {});
const mean = (id, measure) => { let sum = 0; for (let i = 0; i < 20000; i++) sum += measure(INPUTS[id].draw(Math.random)); return sum / 20000; };
const cells = ([v]) => v.length, itself = ([n]) => n;
for (const [id, measure, expected] of [["contains-one", cells, 1], ["repeated-number", cells, 100], ["palindrome", cells, 1000],
  ["josephus", itself, 1000], ["goldbach", itself, 1e12], ["erdos-straus", itself, 1001], ["reach", itself, 16], ["three-friends", itself, 16],
  ["edit-distance", cells, 100], ["edit-distance", ([, t]) => t.length, 100], ["three-sat", cells, 51], ["multiply", ([a]) => a.toString(2).length, 99.2]]) {
  const found = mean(id, measure);
  assert.ok(Math.abs(found / expected - 1) < 0.08, `${id}: ${found} on average, not ${expected}`);
}

// What a visitor sees after a run, in every case.
const tried = (id, source, input, extra) => outcome(press(id, source, input, extra), { ...fact(id), ...extra }, "27/2");
// On a problem that has no program yet.
const unmatched = (id, source, input) => outcome(press(id, source, input, {}, null), fact(id), "");
// It takes one step more than the starting program, so its answers have to be compared.
const longer = (id) => { const p = program(file(id)).at(-1); return `${file(id)}\n(define (longer ${p.params.join(" ")}) (let* ((answer (${p.name} ${p.params.join(" ")}))) answer))`; };
// Another way to write 4/5 than the starting program's.
const OTHER = "(define (f n) (vector 2 5 10))";
for (const [html, expected] of [
  [tried("sort-bytes", file("sort-bytes"), "(vector 200 3 77)"), /<strong>255<\/strong> steps on this input.*Right.*<code>\(vector 3 77 200\)<\/code>.*record, 13\.5, is an average.*How to send a proof.*Size 74 of 1,000 words/s],
  [tried("contains-one", file("contains-one"), null), /steps on average over these 20 random inputs.*Right.*on all 20.*an estimate from 20 inputs\. The record, 13\.5, is the average that was proved\. The real one can be lower\./s],
  [tried("count-ones", file("count-ones"), null), /160\.19.*steps on average over all 256 inputs.*on all 256.*record is 13\.5.*send a program/s],
  [outcome({ done: 256, steps: 256 * 13, exact: true, checked: 256, small: 0, words: 9 }, fact("count-ones"), "27/2"), /<strong>13<.*beats the record.*problem<\/?[^>]*> program <[^>]*>13<\/span> <[^>]*>1<|<strong>13<.*beats the record.*Certified CountOnes\.problem program/s],
  [tried("count-ones", file("count-ones"), "(vector #t #f #t #t #f #f #f #f)"), /is an average.*other Run button/s],
  [tried("contains-one", "(define (f x) #f)", "(vector #f #t)"), /<strong>0<\/strong> steps.*Wrong.*<code>#f<\/code>.*The right answer is <code>#t<\/code>/s],
  [tried("three-in-a-row", "(define (f x) 2)", null), /A wrong answer<\/b> on the input <code>\(vector [^<]*<\/code>\. The program answers.*data-use="\(vector /s],
  [tried("contains-one", "(define (f x) (vector-ref x 2))", "(vector #f #t)"), /The program stopped with an error in <button type="button" data-from="14" data-to="30">line 1<\/button>\.<\/b> It looks for cell 2 of a vector with 2 cells/],
  [tried("three-in-a-row", "(define (g x)\n  (vector-ref x 9))\n(define (f x) (+ 1 (g x)))", null), /It stopped with an error in <button type="button" data-from="16" data-to="32">line 2<\/button>,<\/b> on the input <code>\(vector .*cell 9/s],
  [tried("sort-bytes", "(define (f x) (+ (vector-length x) (- 0 x)))", `(vector${" 7".repeat(150)})`), /data-from="35" data-to="42">line 1/],
  [outcome({ input: `(vector${" 7".repeat(150)})`, say: "1", should: "2" }, fact("sort-bytes"), "9"), /A wrong answer<\/b> on one of the random inputs\. The program/],
  [tried("prime", "(define (f x) (vector-ref (make-vector x 0) 1))", "99999999999"), /This is too much for this page\.<\/b> The program makes a vector that is too large for this page/],
  [tried("contains-one", "(define (f x) <img>)", "(vector)"), /cannot run\.<\/b> <button type="button" data-from="14" data-to="19">Line 1<\/button>: &#39;&lt;img&gt;&#39; is not a name/],
  [tried("contains-one", file("contains-one"), "(vector <img>)"), /cannot be read: &#39;&lt;img&gt;&#39; is not a value/],
  [tried("prime", file("prime"), "97", { maxSize: 30 }), /it has \d+ words, and this problem allows 30/],
  [tried("prime", "(define (f x y) #t)", "97"), /its last procedure, f, takes 2 inputs, and this problem has 1/],
  [tried("prime", r5rs("prime"), "97"), /it begins with the definitions of vector-&gt;number/],
  [unmatched("repeated-number-in-place", "(define (f x) (= 0 (vector-length (vector x))))", "(vector 1)"), /does not allow make-vector, .* or .*, and the program uses vector\./],
  // The proved program is too slow for this.
  [tried("goldbach", "(define (f x) #t)", "9000000000000000000"), /Can’t tell.*answers <code>#t<\/code>.*Try a smaller one/s],
  [tried("goldbach", "(define (f x) #t)", null), /Right<\/b> on [1-9]\d* smaller ones?\. These 20 are too large/],
  [tried("goldbach", "(define (f x) #f)", null), /A wrong answer.*The program answers <code>#f<\/code>\. The right answer is <code>#t/s],
  [tried("goldbach", longer("goldbach"), "20"), /Right.*#t/s],
  [outcome({ done: 100, steps: 900, exact: false, words: 9, checked: 3, small: 100 }, fact("prime"), "9"), /Right<\/b> on 3 of them and on 100 smaller ones\. The other 97 are too large/],
  // Where several answers can be right, one that differs is not called wrong.
  [tried("erdos-straus", OTHER, "5"), /Can’t tell.*\(vector 2 5 10\).*A right answer is <code>\(vector 2 4 20\).*more than one/s],
  [tried("erdos-straus", longer("erdos-straus"), "5"), /Right.*\(vector 2 4 20\)/s],
  [tried("erdos-straus", OTHER, null), /Can’t tell<\/b> for [1-9]\d* of them: the proved program answers something else/],
  // Nothing to compare with.
  [unmatched("prime", "(define (f x) #t)", "97"), /Can’t tell.*answers <code>#t<\/code>.*No program is proved right for this problem yet.*What counts is the average/s],
  [unmatched("prime", "(define (f x) #t)", null), /Can’t tell<\/b> whether it is right.*an estimate from 20 inputs\. <a/s],
  [unmatched("count-ones", file("count-ones"), null), /all 256 inputs.*Can’t tell.*it sets the record.*Certified CountOnes\.problem program/s],
]) { assert.match(html, expected); assert.ok(!/<img>|undefined|NaN|\[object/.test(html), html); }

// A character that no program may hold is shown with its line.
for (const [source, line, why] of [["(define (f x)\n  x) ; it’s", 2, /^the character ’ cannot be in a program\. Use only plain English/], ["\u00a0(define (f x) x)", 1, /^an unusual space or an invisible character cannot be/],
  ["; \u{1f600}\r\n(define (f x) x)", 1, /^the character \u{1f600} cannot be/u]]) {
  const { refused, at } = press("prime", source, "97");
  assert.match(refused, why);
  assert.equal(at.line, line);
}

// The same from the command line, with the average held against the record.
const script = (...args) => {
  const { status, stdout, stderr } = spawnSync("node", ["scripts/try-program.mjs", ...args], { cwd: fileURLToPath(root), env: { ...process.env, BB_DATA: "test-data" }, encoding: "utf8" });
  return `${status} ${stdout}${stderr}`;
};
const kept = (name) => `test-submissions/count-ones/${name}/program.scm`, theFirst = (id) => `test-data/submissions/${id}/starting-program/program.scm`;
for (const [args, expected] of [
  [["count-ones", theFirst("count-ones")], /^0 .*all 256 inputs.*That equals the record, 160\.19, so it would earn nothing\./s],
  [["count-ones", kept("without-proof")], /^0 .*That does not beat the record, 160\.19, so it would earn nothing\./s],
  [["contains-one", theFirst("contains-one")], /^0 .*an estimate.*The record, 27\.5, is the average that was proved\. The real one can be lower\./s],
  [["count-ones", kept("error")], /^1 Wrong on the input \(vector .*cell 8 of.*That is in line 5, column 31\./s],
  [["count-ones", "no/such.scm"], /^2 There is no file no\/such\.scm\.\n$/], [["count-ones", "scripts"], /^2 The file scripts cannot be read\.\n$/],
]) assert.match(script(...args), expected);

// The guide's example is one that the checker's tests accept, and it is the starting program, so it
// wins nothing. The files for agents take it from the guide.
{
  const guide = read("docs/submitting.md"), example = (name) => read(`test-submissions/contains-one/guide-example/${name}`);
  for (const [name, language] of [["program.scm", "scheme"], ["proof.lean", "lean"]]) assert.ok(guide.includes(`\`\`\`${language}\n${example(name)}\`\`\``), `docs/submitting.md shows guide-example/${name}`);
  assert.equal(example("expected.txt"), `accepted ${ledgerOf("contains-one").initialRecord}\n`);
  assert.ok(press("contains-one", example("program.scm"), null).checked === 20 && prepare(program(example("program.scm")))([[false, true]]).steps === prepare(program(file("contains-one")))([[false, true]]).steps);
}

// The box with the program, on a stand-in for the page: nothing can be typed or run before the
// program is there, a program that does not load can be asked for again, and only what a visitor
// wrote is kept.
{
  const button = (data) => ({ dataset: data, disabled: false, hidden: false, closest(what) { return what === "button" ? this : box; } });
  const area = { id: "try-program", closest: () => box }, again = button({ load: "" }), offer = button({ load: "data/start/prime.scm" });
  const trouble = { querySelector: () => again }, runs = [button({ run: "one" }), button({ run: "many" })];
  const parts = { "#try-program": area, ".unloaded": trouble, ".from [data-load]": offer, ".editor code": { style: {} }, ".editor": { classList: { add() {} } }, "#try-input": {} };
  const box = { dataset: { try: "prime" }, querySelector: (what) => parts[what], querySelectorAll: (what) => [...(what.includes("[data-run]") ? runs : []), offer, again] };
  const kept = new Map(), key = "your program for prime", mine = "(define (f x) #t)", theirs = file("prime");
  globalThis.localStorage = { getItem: (k) => kept.get(k) ?? null, setItem: (k, v) => kept.set(k, v), removeItem: (k) => kept.delete(k) };
  let answer; // the server's, once the test gives it
  globalThis.fetch = () => new Promise((yes, no) => { answer = (text) => (text === null ? no(new Error("no network")) : yes({ ok: true, text: async () => text })); });
  const visit = () => { Object.assign(area, { value: "", readOnly: false, placeholder: "" }); trouble.hidden = box.isConnected = true; return tryit.start({ querySelector: () => box }); };
  const now = () => ({ text: area.value, says: area.placeholder, closed: area.readOnly, still: runs.every((b) => b.disabled), trouble: !trouble.hidden });
  const settled = () => new Promise((done) => { setTimeout(done); });
  const WAITING = { text: "", says: "Loading the program…", closed: true, still: true, trouble: false }, READY = { text: theirs, says: "", closed: false, still: false, trouble: false };

  let there = visit();
  assert.deepEqual([now(), offer.disabled], [WAITING, true]);
  answer(r5rs("prime"));
  await there;
  assert.deepEqual([now(), offer.disabled, kept.size], [READY, false, 0]);
  // It does not load, or something else comes in its place.
  for (const text of [null, "<!doctype html><title>Sign in…</title>"]) {
    there = visit();
    answer(text);
    await there;
    assert.deepEqual([now(), again.disabled, offer.disabled], [{ ...WAITING, says: "", trouble: true }, false, false]);
    tryit.click(again);
    assert.deepEqual(now(), WAITING);
    answer(r5rs("prime"));
    await settled();
    assert.deepEqual(now(), READY);
  }
  // Somebody's own program stays, also when another one does not load in its place.
  area.value = mine;
  tryit.typed(area);
  await visit();
  assert.deepEqual([now(), kept.get(key)], [{ ...READY, text: mine }, mine]);
  globalThis.confirm = () => true;
  tryit.click(offer);
  answer(null);
  await settled();
  assert.deepEqual([now(), kept.get(key)], [{ ...READY, text: mine, trouble: true }, mine]);
  // A program that comes after its page was left changes nothing.
  tryit.click(offer);
  box.isConnected = false;
  answer(r5rs("prime"));
  await settled();
  assert.deepEqual([area.value, kept.get(key)], [mine, mine]);
  // What was kept by mistake is dropped.
  for (const text of ["Loading the program…", "Loading the program", "Loading the program… x", "xLoading the program…", "; The program did not load. Reload the page to try again.", " "]) {
    kept.set(key, text);
    there = visit();
    assert.deepEqual(now(), WAITING, text);
    answer(r5rs("prime"));
    await there;
    assert.deepEqual([now(), kept.size], [READY, 0]);
  }
  for (const [text, rest] of [[`Loading the program…${mine}`, mine], [`; Loading the vector\n${mine}`, `; Loading the vector\n${mine}`], ["; an idea", "; an idea"]]) assert.equal(tryit.own(text), rest);
}

// "How it works" says that a whole interpreter takes less than 50 lines.
assert.ok(read("scripts/scheme.py").split('"""')[2].split("\n").filter((l) => l.trim()).length < 50);

// Colors never change a program: without its tags, the painted text is the text.
const unpainted = (html) => html.replace(/<\/?span[^>]*>/g, "");
for (const text of ["", "(define (f x) \"<img>", "; <b>&\n)(\t12a -3 \"", "-- a\ndef x := scheme! \"(define (f x) 1)\" <-\n--"]) {
  assert.equal(unpainted(scheme(text)), esc(text));
  assert.equal(unpainted(lean(text)), esc(text));
}
assert.ok(scheme("(define (go n) (go -5))").includes('<span class="p-name">go</span> n'));

// Every page ends with the license, also when the records do not load.
assert.match(read("scripts/site/page.html"), /<footer>[^]*AGPLv3\.0[^]*<\/footer>/);

// Every place that names the disk space for the setup names the same number.
const gigabytes = /SETUP_GB = (\d+)/.exec(read("scripts/site/agent_text.py"))[1];
for (const doc of ["CONTRIBUTING.md", "docs/submitting.md"]) assert.ok(read(doc).includes(`about ${gigabytes} GB`), doc);

// Every page renders: on new boards, on those that only have the program they started with, and
// on those where somebody lowered the record.
const bare = { ...problems[0], id: "bare", title: "Another problem" };
const all = [...some, bare], NEW = 0, STARTED = 1, BEATEN = 2;
INPUTS.bare = INPUTS[problems[0].id];
const allWords = { ...words, bare: { ...words[problems[0].id], featured: false } };
const LEDGERS = [
  { initialRecord: null, record: null, issued: "0", balances: [], submissions: [] },
  { initialRecord: "101/2", record: "101/2", issued: "0", balances: [], submissions: [{ ...s("start", "erin", "101/2", "101/2", "0"), agent: null, model: null }] },
  { initialRecord: "101/2", record: "1", issued: "99/2", balances: [{ account: "alice", points: "99/2" }],
    submissions: [s("start", "erin", "101/2", "101/2", "0"), { ...s("a", "alice", "101/2", "1", "99/2"), agent: "Claude <Code>", model: null }] }];
// What data/problems.json says of a problem, as scripts/site/build.py writes it.
const lineOf = (p, w, l) => { const king = holder(l) || null; return { id: p.id, title: p.title, inputsRun: p.inputsRun, plain: w.plain, topic: w.topic, win: w.win, featured: w.featured, first: w.first,
  rules: w.rules.map((r) => r.name), start: l.initialRecord, record: l.record, submissions: l.submissions.length, king: king && { account: king.account, recordedAt: king.recordedAt } }; };
const site = (state) => {
  const boards = Object.fromEntries(all.map((p) => [p.id, { problem: p, words: allWords[p.id], closed: null, ledger: LEDGERS[state] }]));
  const lines = Object.values(boards).map((b) => lineOf(b.problem, b.words, b.ledger)), one = boards[problems[0].id];
  return { boards, lines, url: "https://example.org/", closed: [], trial: true,
    front: { problems: lines.length, open: state === STARTED ? lines.length : 0, easy: 7, topics: topics(lines), rows: lines.slice(0, 6),
      newest: state === BEATEN ? [{ ...one.ledger.submissions[1], problem: { id: one.problem.id, title: one.problem.title } }] : [] },
    queue: { paused: false, perAccountPerDay: 10, mostPerAccountPerDay: 50, othersPerDay: 50, waitDays: 3, count: 0, waiting: [] },
    setupGB: Number(gigabytes), dataCommit: "abc", repository: "ottojung/BetterBound" };
};
const PROGRAM = "; what it is\n(define (f x) \"<img>\")\n";
// The build writes what these tests take for granted.
{
  const out = mkdtempSync(join(tmpdir(), "site-"));
  execFileSync("python3", ["scripts/site/build.py", "--data", "test-data", "--out", out], { cwd: fileURLToPath(root), stdio: "ignore" });
  const built = (path) => JSON.parse(readFileSync(join(out, "data", path), "utf8")), { boards, ...st } = site(NEW), theirs = built("site.json");
  // test-data has a few boards, and all other problems are new.
  const real = readdirSync(new URL("test-data/problems/", root)), other = (id) => id !== "bare" && !real.includes(id);
  const mine = [...st.lines.filter((e) => e.featured), ...st.lines.filter((e) => !e.featured)].filter((e) => other(e.id));
  if (some === problems) assert.deepEqual(built("problems.json").filter((e) => other(e.id)), mine);
  for (const p of some.filter((x) => other(x.id))) assert.deepEqual(built(`boards/${p.id}.json`), boards[p.id], p.id);
  for (const id of real) {
    const b = built(`boards/${id}.json`), l = ledgerOf(id), { program } = built(`submissions/${id}/0.json`)[l.submissions.findIndex((x) => x.id === first(l).id)];
    assert.deepEqual([b.ledger.record, b.ledger.submissions.map((x) => [x.id, x.points])], [l.record, l.submissions.map((x) => [x.id, x.points])], id);
    assert.ok(readFileSync(join(out, "data", "start", `${id}.scm`), "utf8") === r5rs(id) && program === r5rs(id), id);
    assert.ok(readFileSync(join(out, "agents", `${id}.txt`), "utf8").includes(`${id}/${first(l).id}/proof.lean`), id);
  }
  delete st.lines;
  for (const [here, there] of [[st, theirs], [st.front, theirs.front]]) assert.deepEqual(Object.keys(here).filter((k) => !(k in there)), []);
  assert.deepEqual(theirs.front.topics, topics(built("problems.json")));
  // The front page shows no problem twice, and its examples are the ones that the list puts first.
  const shown = [...theirs.front.rows.map((e) => e.id), ...KINDS.map(([, id]) => id)];
  assert.deepEqual([theirs.front.rows.length, new Set(shown).size], [6, 8], `the front page shows six problems and two examples: ${shown}`);
  assert.deepEqual(KINDS.map(([, id]) => id).sort(), problems.map((p) => p.id).filter((id) => words[id].featured).sort());
  assert.ok(theirs.front.rows[0].id === "three-sat" && theirs.front.rows[0].title.startsWith("3-SAT"));
  // Every address that carries a version carries the same one.
  const versions = new Set([theirs.version, ...[...readFileSync(join(out, "index.html"), "utf8").matchAll(/\?v=(\w+)/g), ...readFileSync(join(out, "js/main.js"), "utf8").matchAll(/(?:\?v=|data\.site\(")(\w+)/g)].map((m) => m[1])]);
  assert.equal(versions.size, 1);

  // Every page is a file of its own that says what it is about, and the list for search engines has
  // them all. Every link inside the site leads to a file and a place in it that are there.
  const { url } = theirs, files = readdirSync(out, { recursive: true }).filter((f) => f.endsWith(".html")), file = (f) => readFileSync(join(out, f), "utf8");
  const listed = [...file("sitemap.xml").matchAll(/<loc>([^<]+)</g)].map(([, a]) => a), drawn = new Map(files.map((f) => [f, file(f)]));
  assert.deepEqual(files.sort(), ["404.html", ...listed.map((a) => `${a.slice(url.length)}index.html`)].sort());
  assert.equal(listed.length, 8 + problems.length);
  assert.ok(file("robots.txt").includes(`${url}sitemap.xml`));
  const meta = (html, name) => new RegExp(`<meta (?:name|property)="${name}" content="([^"]*)">`).exec(html)[1], choices = new Set();
  for (const [f, html] of drawn) {
    assert.ok(!/\{\{|undefined|NaN|\[object/.test(html), f);
    assert.equal(html.match(/<h1/g).length, 1, f);
    assert.ok(meta(html, "description").length > 30 && meta(html, "og:title") && html.includes(`<link rel="canonical" href="${meta(html, "og:url")}">`), f);
    for (const [, link] of html.matchAll(/ (?:href|src|data-load)="([^"]*)"/g)) {
      if (/^(?:https:|data:)/.test(link)) continue;
      const [, path, choice, place] = /^([^?#]*)(\?[^#]*)?(?:#(.*))?$/.exec(link), target = path === "" ? f : `${path.slice(1)}${path.endsWith("/") ? "index.html" : ""}`;
      assert.ok((path === "" || path.startsWith("/")) && existsSync(join(out, target)), `${f} links to ${link}`);
      if (place) assert.ok(drawn.get(target).includes(`id="${place}"`), `${f} links to ${link}`);
      if (choice && target.endsWith(".html")) choices.add(`${path}${choice.replaceAll("&amp;", "&")}`);
    }
  }
  for (const about of [(html) => /<title>([^<]*)/.exec(html)[1], (html) => meta(html, "og:url")]) assert.equal(new Set([...drawn].filter(([f]) => f !== "404.html").map(([, html]) => about(html))).size, listed.length);
  for (const p of problems) {
    const html = drawn.get(`problem/${p.id}/index.html`);
    assert.ok(meta(html, "og:url") === `${url}problem/${p.id}/` && meta(html, "og:title") === esc(p.title) && meta(html, "description").startsWith(esc(words[p.id].plain)), p.id);
    assert.ok(html.split("<main")[1].includes(esc(words[p.id].plain)), p.id);
  }
  // The pages for a choice are drawn in the browser, by the same code: here every one that a link asks for.
  const code = (name) => import(pathToFileURL(join(out, `js/${name}.js`)) + `?v=${theirs.version}`), { page, names } = { ...await code("pages"), ...await code("address") };
  assert.ok([...choices].some((x) => x.includes("?submission=")) && [...choices].some((x) => x.startsWith("/submit/")));
  (await code("data")).from((path) => (existsSync(join(out, "data", path)) ? built(path) : null));
  const asked = async (address) => page(theirs, names(new URL(address, url).pathname), new URL(address, url).searchParams);
  for (const x of choices) assert.notEqual((await asked(x)).title, "Not found", x);
  for (const [x, what] of [["/nope/", "page"], ["/problem/", "page"], ["/problem/nope/", "page"], ["/how/x/", "page"], ["/constructor/", "page"], [`/problem/${real[0]}/x/`, "page"],
    ["/submit/?problem=nope", "problem"], ["/agents/?problem=nope", "problem"], [`/problem/${real[0]}/?submission=nope`, "submission"]]) assert.ok((await asked(x)).html.includes(`<h1>No such ${what}</h1>`), x);
  assert.ok(drawn.get("404.html").includes("<h1>No such page</h1>"));
}
const home = (st) => front(st, KINDS.map(([, id]) => st.boards[id] || null)), catalog = (st, query) => list_(st, entries(st.lines), query);
const problem = (st, gh, id) => problemPage(st, gh, st.boards[id] || null, INPUTS[id]), agents = (st, gh, id) => agentsPage(st, entries(st.lines), st.boards[id]?.problem || null);
const submit = (st, gh, id) => submitPage(st, gh, entries(st.lines), st.boards[id] || st.boards[st.front.rows[0].id]);
const submission = (st, gh, id, sid) => {
  const b = st.boards[id], s = b.ledger.submissions.find((x) => x.id === sid);
  return submissionPage(gh, s ? { ...b, submission: { ...s, pr: "1", checkedBy: "abc", signed: true, program: PROGRAM,
    verdict: { lean: "Lean (version 4.37.0)", checkers: ["Lean 4.37.0 kernel", "con-ron (shipped with Lean 4.37.0)"], mathlib: "abc", heartbeats: 1, budget: 2,
      axioms: ["propext"], exportSha256: "00", exportRun: "https://github.com/x" } } } : null);
};
const gh = (path) => `https://github.com/ottojung/BetterBound/${path}`;
const clean = (page, what) => { const bad = /.{0,80}(undefined|NaN|\[object).{0,40}/.exec(page.html); assert.ok(page.html.length > 0 && !bad, `${what}: ${bad?.[0]}`); };
for (const state of [NEW, STARTED, BEATEN]) {
  const st = site(state), full = state === BEATEN;
  for (const [what, page] of Object.entries({ home: home(st), how: how(st, gh), catalog: catalog(st, ""), agents: agents(st, gh), support: support(st, gh), rules: rules(st, gh) })) clean(page, what);
  for (const p of all) {
    const page = problem(st, gh, p.id);
    clean(page, p.id);
    // Every problem gets the same page: the same parts in the same order.
    const parts = (html) => html.match(/<h[23]>[^<]*/g).join();
    assert.equal(parts(page.html), parts(problem(st, gh, all[0].id).html), `${p.id} has the parts of every other problem`);
    assert.ok(page.html.includes(esc(p.title)) && page.html.replaceAll("<wbr>", "").includes(`https://example.org/agents/${p.id}.txt`), p.id);
    clean(submit(st, gh, p.id), p.id);
    clean(agents(st, gh, p.id), p.id);
    if (full) {
      clean(submission(st, gh, p.id, "a"), p.id);
      assert.ok(submission(st, gh, p.id, "a").html.includes("Lean 4.37.0 kernel and con-ron"), p.id);
      assert.ok(page.html.includes(`data/programs/${p.id}.scm`), p.id);
      const download = /href="data:text\/plain;charset=utf-8,([^"]*)" download="([^"]*)"/.exec(submission(st, gh, p.id, "a").html);
      assert.deepEqual([decodeURIComponent(download[1]), download[2]], [PROGRAM, `${p.id}-a.scm`], "the program can be saved as it is");
      for (const html of [page.html, submission(st, gh, p.id, "a").html]) {
        assert.ok(html.includes("with Claude &lt;Code&gt;") && html.includes(`${percent("101/2", "1")} lower`), p.id);
      }
    }
  }
  for (const p of all) {
    const html = problem(st, gh, p.id).html;
    // A new problem says nothing yet about the program its board starts with.
    for (const part of [esc(allWords[p.id].start), `data/start/${p.id}.scm`].filter(Boolean)) assert.equal(html.includes(part), state !== NEW, p.id);
    assert.equal(/There is no program here yet/.test(html) && /no record yet/.test(html), state === NEW, p.id);
  }
}

// Every submission is the same two files. Where every input is run, the page writes the proof.
const few = all.filter((p) => p.inputsRun > 0), unmarked = (html) => html.replace(/<[^>]*>/g, "");
assert.ok(few.length && few.length < all.length);
const started = site(STARTED), beaten = site(BEATEN);
for (const p of some) {
  const guide = submit(started, gh, p.id).html, page = problem(started, gh, p.id).html, one = submission(beaten, gh, p.id, "a").html;
  const program = p.inputsRun > 0;
  for (const name of ["program.scm", "proof.lean"]) assert.ok(guide.includes(`submissions/${p.id}/your-folder-name/${name}`) && one.includes(`submissions/${p.id}/a/${name}`), p.id);
  assert.equal(unmarked(guide).includes(esc(proofFor(p, "101/2"))), program, p.id);
  assert.equal(guide.includes("lake build"), !program, p.id);
  assert.equal(page.includes(`all ${p.inputsRun} possible inputs`), program, p.id);
  assert.equal(one.includes("Lean ran the program on all"), program, p.id);
}

// The trial is named once on each of these pages while it lasts, and nowhere after it. The front page leaves it to them.
for (const trial of [true, false]) {
  const st = { ...site(STARTED), trial };
  for (const page of [rules(st, gh), submit(st, gh, problems[0].id), submit(st, gh, few[0].id)]) assert.equal((page.html.match(/public launch/gi) || []).length, trial ? 1 : 0, page.title);
  assert.ok(!/public launch/i.test(home(st).html));
}

// A closed board: its page has the records and says why it closed, and nothing invites
// anybody to beat it. No list, choice or count of the open problems has it.
{
  const st = site(BEATEN), p = problems[0], shut = { closedAt: "2027-01-02", why: "It <b>missed</b> a case.", next: problems[1].id, nextTitle: problems[1].title, commit: "0".repeat(40) };
  const left = st.lines.filter((e) => e.id !== p.id), one = { ...st, lines: left, front: { ...st.front, rows: left.slice(0, 6), newest: [] },
    boards: { ...st.boards, [p.id]: { ...st.boards[p.id], closed: shut } }, closed: [{ id: p.id, title: p.title, closedAt: shut.closedAt, record: "1" }] };
  const page = problem(one, gh, p.id), text = page.html;
  clean(page, "closed");
  for (const part of ["closed on", "It &lt;b&gt;missed&lt;/b&gt; a case.", toProblem(problems[1].id), "alice", `blob/${"0".repeat(40)}/`, "How the record fell"]) assert.ok(text.includes(part), part);
  assert.ok(!/(submit|agents)\/\?problem|data-try|record to beat/.test(text));
  clean(submission(one, gh, p.id, "a"), "a submission on a closed board");
  const listed = catalog(one, "").html;
  assert.ok(listed.includes("Closed boards") && !catalog(st, "").html.includes("Closed boards"));
  assert.ok(!home(one).html.includes(`${toProblem(p.id)}"`) && !submit(one, gh).html.includes(`value="${p.id}"`));
}

// The queue page: empty, paused, and every reason to wait. Text from pull requests is never markup.
const openedAt = "2026-12-24T17:00:00Z", waiting = ["its turn", "daily limit", "their check", "pause", "<img>"].map((waitingFor, i) =>
  ({ pr: 40 + i, account: "<img>", problem: [problems[0].id, "<img>", null][i % 3], title: [problems[0].title, null, null][i % 3], id: "x", openedAt, waitingFor }));
for (const [paused, open] of [[false, []], [true, []], [false, waiting], [true, waiting]]) {
  const st = { ...site(STARTED), queue: { paused, perAccountPerDay: 10, mostPerAccountPerDay: 50, othersPerDay: 50, waitDays: 3, count: open.length * 300, waiting: open } };
  clean(queue(st, gh), "queue");
  assert.ok(!(queue(st, gh).html + line(st)).includes("<img>"));
}

// The catalog finds, narrows and orders problems, and its address keeps the choice.
const base = { ...words[problems[0].id], featured: false, first: false, topic: "Other", win: "program", rules: [] };
const list = entries(Array.from({ length: 60 }, (_, i) => lineOf({ ...bare, id: `p${i}`, title: `Task ${i}` }, { ...base,
  ...{ 7: { featured: true, topic: "Sorting" }, 8: { topic: "Text", win: "proof" },
    10: { topic: "Primes", win: "both", rules: [{ name: "Tiny programs", text: "x" }] } }[i] }, i === 9 ? ledger : { ...ledger, submissions: [], balances: [] })));
const found = (query) => select(list, parse(query, list)).map((e) => e.id);
assert.deepEqual(select(entries(site(STARTED).lines), parse("proof=none", [])).map((e) => e.id).sort(), few.map((p) => p.id).sort());
assert.deepEqual(found("q=task+8"), ["p8"].concat(found("q=task+8").slice(1)));
assert.deepEqual(found("topic=Text"), ["p8"]);
assert.deepEqual(found("win=proof&q=nothing"), []);
assert.deepEqual([found("win=proof"), found("win=program").length, found("q=tiny")], [["p8", "p10"], 59, ["p10"]]);
assert.deepEqual([found("state=start").length, found("state=beaten")], [59, ["p9"]]);
assert.equal(found("sort=newest")[0], "p9");
assert.equal(found("sort=quiet").at(-1), "p9");
assert.equal(address(parse("topic=Two+words&q=", [{ topic: "Two words" }])), `${to("problems")}?topic=Two+words`);
// Large and small letters are the same, and a choice that does not exist is none.
assert.deepEqual(found("topic=text&state=Beaten&win=PROGRAM").concat(found("topic=TEXT")), ["p8"]);
for (const wrong of ["win=bogus", "win=constructor", "win=both", "topic=Sortin", "state=x&proof=x&sort=x"]) assert.equal(address(parse(wrong, list)), to("problems"), wrong);
// The number beside each choice is how many problems it would show. "All" has none.
for (const query of ["", "win=proof", "q=task+1&state=start", "topic=Text&win=program", "topic=Other&proof=none&state=beaten"]) {
  const f = parse(query, list);
  for (const [, key, value, n] of filters(list, f).matchAll(/name="(\w+)" value="([^"]+)"[^]*?<small>([\d,]+)</g)) assert.equal(Number(n), select(list, { ...f, [key]: value }).length, `${query}: ${key}=${value}`);
}
// A long list shows its first rows, and many topics are folded away, but never the chosen one.
{
  const topic = (i) => `Topic ${String(i).padStart(2, "0")}`, many = entries(Array.from({ length: 90 }, (_, i) => ({ ...list[0], id: `m${i}`, topic: topic(i % 30) })));
  assert.equal(results(many, parse("", many)).match(/<li /g).length, 40);
  assert.ok(results(many, parse("", many)).includes("Show 40 more"));
  const open = (query) => filters(many, parse(query, many)).split("<details>")[0];
  assert.ok(open("").includes(topic(3)) && !open("").includes(topic(29)) && open("topic=Topic+29").includes(topic(29)));
}
// A crowded board: everybody is on it, the first rows are drawn, and the drawing stays small.
{
  const n = 3000, crowd = { initialRecord: String(2 * n), record: String(n), submissions: [], balances: [] };
  for (let i = 0; i < n; i++) {
    crowd.submissions.push(s(`c${i}`, `a${i % 700}`, String(2 * n - i), String(2 * n - i - 1), "1"));
    if (i < 700) crowd.balances.push({ account: `a${i}`, points: "4" });
  }
  assert.equal(standings(crowd).length, 700);
  assert.equal(standings(crowd)[0].account, holder(crowd).account);
  const page = problemPage(site(STARTED), gh, { problem: bare, words: allWords.bare, closed: null, ledger: crowd }, INPUTS.bare).html;
  assert.ok(page.length < 400000, `the page of a crowded board has ${page.length} characters`);
  assert.ok(page.includes("Show 100 more") && page.includes("3,000 submissions, oldest to newest") && page.includes("13 submissions&lt;/b&gt;"));
}
// The front page's drawing: it starts full, every event lowers the record to its
// own number, and the end of a round is the start of the next.
{
  const full = at(0), last = at(LENGTH);
  assert.equal(full.record, 1000);
  assert.equal(last.record, 1000);
  const gone = (x) => Math.abs(x) < 1e-9;
  assert.ok(full.events.every((e) => !e.cut && gone(e.named)) && last.events.every((e) => gone(e.named) && gone(e.loose)));
  assert.equal(at(DONE).record, EVENTS.at(-1)[1]);
  assert.ok(EVENTS.every(([name], i) => name && at(DONE).events[i].named === 1));
  for (let t = 0, before = 1000; t < DONE; t += .05) { const { record } = at(t); assert.ok(record <= before); before = record; }
  assert.ok(EVENTS.every(([name]) => meter().includes(name)));
}

// The website has one address, and works in any folder of any domain. The old address is left
// only in the name of the check's signed results: records are signed with that name.
{
  const { url } = JSON.parse(read("config/site.json")), old = /ottojung\.github\.io\/BetterBound(?!\/attestations\/)/i;
  const files = (...paths) => execFileSync("git", ["ls-files", "-z", ...paths], { cwd: fileURLToPath(root), encoding: "utf8" }).split("\0").filter((f) => /\.(md|yml|py|sh|mjs|js|html|json|css|lean)$/.test(f));
  for (const file of files()) assert.ok(!old.test(read(file)), `${file} has the old address`);
  assert.ok(/^https:\/\/[^/]+\/$/.test(url) && read("scripts/submit.sh").includes(`\nsite=${url.slice(0, -1)}\n`), "config/site.json and scripts/submit.sh");
  for (const file of ["README.md", "CONTRIBUTING.md", "AGENTS.md", "docs/submitting.md", ".github/ISSUE_TEMPLATE/config.yml"]) assert.ok(read(file).includes(url), file);
  for (const file of files("site")) assert.ok(!/(?:href|src)=["']\/|(?:fetch|URL|url)\(["'`]?\/|from ["']\//.test(read(file)), `${file} asks for a file at the top of the domain`);
}

console.log("website checks passed");
