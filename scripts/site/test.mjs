// Checks the website's arithmetic and its ranking. Run: node scripts/site/test.mjs
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { cmp, sub, ratio, short, percent, axisLabel } from "../../site/js/num.js";
import { standings, holder, board } from "../../site/js/board.js";
import { tape } from "../../site/js/tape.js";
import { at, meter, DONE, EVENTS, LENGTH } from "../../site/js/meter.js";
import { steps } from "../../site/js/steps.js";
import { home, problem, submission } from "../../site/js/views.js";
import { how, submit } from "../../site/js/guide.js";
import { support } from "../../site/js/support.js";
import { rules } from "../../site/js/rules.js";
import { queue, line } from "../../site/js/queue.js";
import { agents } from "../../site/js/agents.js";
import { catalog, entries, sample, select, parse, address, WINS } from "../../site/js/catalog.js";
import { esc } from "../../site/js/text.js";
import { INPUTS, Misread } from "../../site/js/inputs.js";
import { alone } from "../../site/js/scheme.js";
import { attempt } from "../../site/js/attempt.js";
import { outcome } from "../../site/js/tryit.js";
import { scheme, lean } from "../../site/js/paint.js";

const root = new URL("../../", import.meta.url);

// Exact comparisons, also where floating point cannot tell numbers apart.
assert.equal(cmp("15/2", "30/4"), 0);
assert.equal(cmp("100000000000000000001", "100000000000000000000"), 1);
assert.equal(cmp(sub("8", "15/2"), "1/2"), 0);
assert.equal(ratio("1" + "0".repeat(400), "4" + "0".repeat(400)), 0.25);

// Short forms, and whether they are exact.
for (const [s, text, exact] of [
  ["0", "0", true], ["1234567", "1,234,567", true], ["15/2", "7.5", true],
  ["1/3", "0.3333", false], ["2000/3", "666.67", false], ["1/1000000", "1 × 10⁻⁶", true],
  ["1" + "0".repeat(80), "1 × 10⁸⁰", true],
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
assert.match(board(anna), /class="first"[^]*anna[^]*Holds the record[^]*>1 point<[^]*zed[^]*995 points/);
assert.equal(board(anna).match(/Holds the record/g).length, 1);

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
assert.ok(board(named).includes("2 records, the last one 14.3% lower, <time") && !board(ledger).includes("with "));

// Every problem is represented the same way: the registry gives each the same
// fields, and the hand-written words give each the same fields, every one filled.
// Only the front page's choice of examples (featured, first) singles problems out.
const read = (path) => readFileSync(new URL(path, root), "utf8");
const problems = JSON.parse(read("site/problems.json")), words = JSON.parse(read("site/words.json"));
const FIELDS = ["budget", "forbids", "id", "initialRecord", "inputsRun", "module", "oneAnswer", "problemConst", "sizeCap", "summary", "title"];
const WORDS = ["by", "examples", "featured", "first", "hint", "likely", "plain", "rules", "start", "topic", "win"];
for (const p of problems) assert.deepEqual(Object.keys(p).sort(), FIELDS, `${p.id}: the registry's fields`);
assert.deepEqual(Object.keys(words).sort(), problems.map((p) => p.id).sort(), "words for exactly the registry's problems");
for (const p of problems) {
  for (const file of [`site/programs/${p.id}.scm`, `test-submissions/${p.id}/reference/Submission.${p.inputsRun ? "scm" : "lean"}`]) assert.ok(existsSync(new URL(file, root)), file);
}
for (const [id, w] of Object.entries(words)) {
  assert.deepEqual(Object.keys(w).sort(), WORDS, `${id}: the words' fields`);
  for (const k of ["by", "topic", "plain", "likely", "start", "hint"]) assert.ok(typeof w[k] === "string" && w[k], `${id}: ${k}`);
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

// Every problem can be tried out: it has the same fields, its inputs can be
// written and read back, and inputs drawn at random have the size they should.
assert.deepEqual(Object.keys(INPUTS).sort(), problems.map((p) => p.id).sort(), "site/js/inputs.js has exactly the registry's problems");
const TRY = ["cells", "draw", "every", "how", "read", "sample", "say", "write"];
for (const [id, entry] of Object.entries(INPUTS)) {
  assert.deepEqual(Object.keys(entry).sort(), TRY, `${id}: the fields of its inputs`);
  assert.throws(() => entry.read("?"), Misread, id);
  for (let i = 0; i < 200; i++) {
    const x = i ? entry.draw(Math.random, i < 100 ? 0.01 : 0.1) : entry.read(entry.sample);
    assert.deepEqual(entry.read(entry.write(x)), x, `${id}: ${entry.write(x)}`);
  }
}
// One press of Run, with the starting program to compare with.
const file = (id) => alone(read(`site/programs/${id}.scm`)), fact = (id) => problems.find((p) => p.id === id);
const press = (id, program, input, extra) => attempt({ facts: { ...fact(id), ...extra }, program, proved: file(id), input, draws: 20, patience: 1000 }, () => {});

// Where the checker runs every input, the page runs the same ones: the average of the
// proved reference program is the starting record.
for (const p of problems) {
  const { every, write } = INPUTS[p.id];
  assert.equal(every ? new Set(every().map(write)).size : 0, p.inputsRun, `${p.id}: the inputs that are run`);
  if (!every) continue;
  const r = press(p.id, file(p.id), null);
  assert.ok(r.exact && r.done === p.inputsRun && cmp(`${r.steps}/${r.done}`, p.initialRecord) === 0, `${p.id}: ${JSON.stringify(r)}`);
}

// The examples on the problems' pages say what the proved programs answer, wherever they
// are written as the page reads an input. The example in a program's file is the page's.
{
  let checked = 0;
  for (const [id, { examples }] of Object.entries(words)) {
    const { cells, sample, say } = INPUTS[id], input = cells(INPUTS[id].read(sample));
    const written = typeof input === "object" ? `(vector ${Array.from(input).join(" ")})` : String(input);
    assert.ok(read(`site/programs/${id}.scm`).includes(` ${written}))\n`), `${id}: the sample in its Lean entry is not ${written}`);
    for (const [asked, told] of examples) {
      let r;
      try { r = press(id, file(id), asked); } catch (e) { if (e instanceof Misread) continue; throw e; }
      const answer = { "1, which means yes": "yes", "0, which means no": "no", "an empty row, which means none": "none" }[r.say] || r.say;
      assert.ok(told === answer || told.startsWith(answer) && /^[^\w]/.test(told.slice(answer.length)), `${id}: ${asked} gives ${answer}, not ${told}`);
      checked++;
    }
  }
  assert.ok(checked > 40, `${checked} examples could be checked`);
}
const mean = (id, measure) => { let sum = 0; for (let i = 0; i < 20000; i++) sum += measure(INPUTS[id].draw(Math.random)); return sum / 20000; };
for (const [id, measure, expected] of [["contains-one", (x) => x.length, 1], ["repeated-number", (x) => x.length, 100], ["palindrome", (x) => x.length, 1000],
  ["josephus", (n) => n, 1000], ["goldbach", (n) => n, 1e12], ["erdos-straus", (n) => n, 1001], ["reach", (x) => x.size, 16], ["three-friends", (x) => x.size, 16],
  ["edit-distance", ([s]) => s.length, 100], ["edit-distance", ([, t]) => t.length, 100], ["three-sat", (x) => x.length, 51]]) {
  const found = mean(id, measure);
  assert.ok(Math.abs(found / expected - 1) < 0.08, `${id}: ${found} on average, not ${expected}`);
}

// What a visitor sees after a run, in every case.
const tried = (id, program, input, extra) => outcome(press(id, program, input, extra), { id, cap: 10240, record: "27/2" });
const reference = (id) => read(`site/programs/${id}.scm`);
// Always 1/2 + 1/5 + 1/10, which is right for 5 and not the starting program's answer.
const OTHER = `(define (f n) (define cells 17) (define v 0) (define one 1) (define at 0) (define (put i) (set! at i) (vector-set! v at one))
  (set! v (make-vector cells 0)) (put 0) (put 1) (put 2) (put 3) (put 6) (put 9) (put 11) (put 14) (put 16) v)`;
// It takes one step more than the starting program, so its answers have to be compared.
const longer = (id) => file(id).replace(/(\S+)\)\s*$/, "(set! $1 $1) $1)");
for (const [html, expected] of [
  [tried("sort-bytes", reference("sort-bytes"), "200, 3, 77"), /<strong>421<\/strong> steps on this input.*Right.*3, 77, 200.*record, 13\.5, is an average.*How to send a proof/s],
  [tried("contains-one", reference("contains-one"), null), /steps on average over these 20 random inputs.*Right.*on all 20.*an estimate from 20 inputs/s],
  [tried("count-ones", reference("count-ones"), null), /<strong>56<\/strong> steps on average over all 256 inputs.*on all 256.*record is 13\.5.*send a program/s],
  [outcome({ done: 256, steps: 256 * 13, exact: true, bytes: 9 }, { id: "count-ones", cap: 99, record: "27/2" }), /<strong>13<.*beats the record/s],
  [tried("count-ones", reference("count-ones"), "1 0 1 1 0 0 0 0"), /is an average.*other Run button/s],
  [tried("contains-one", "(define (f x) (define y 0) y)", "0 1"), /<strong>3<\/strong> steps.*Wrong.*0, which means no.*The right answer is 1, which means yes/s],
  [tried("three-in-a-row", "(define (f x) (define y 2) y)", null), /A wrong answer.*data-use/s],
  [tried("contains-one", "(define (f x) (define y (vector->number x)) (set! x (vector-ref x y)) y)", "0 1"), /stopped with an error<\/b> after 5 steps\. It looks for cell 2 of a vector with 2 cells/],
  [tried("prime", "(define (f x) (define v (make-vector x 0)) x)", "99999999999"), /stopped with an error<\/b>\. The program makes a vector that is too large for this page/],
  [tried("contains-one", "(define (f x) <img>)", "0 1"), /cannot run:<\/b> not a|cannot run:<\/b> .*not/],
  [tried("prime", reference("prime"), "97", { sizeCap: 50 }), /too long for this problem, which allows 50 bytes/],
  [tried("repeated-number-in-place", "(define (f x) (define n 0) (define v (make-vector x 0)) n)", "1"), /does not allow make-vector or number-&gt;vector/],
  // The proved program is too slow for this, or it is only one of several that can be right.
  [tried("goldbach", "(define (f x) (define y 1) y)", "9000000000000000000"), /Can’t tell.*answers 1, which means yes.*Try a smaller one/s],
  [tried("goldbach", "(define (f x) (define y 1) y)", null), /Right<\/b> on [1-9]\d* smaller ones?\. These 20 are too large/],
  [tried("goldbach", "(define (f x) (define y 0) y)", null), /A wrong answer.*The program answers 0, which means no\. The right answer is 1/s],
  [tried("goldbach", longer("goldbach"), "20"), /Right.*1, which means yes/s],
  [outcome({ done: 100, steps: 900, exact: false, bytes: 9, checked: 3, small: 100, other: 0 }, { id: "prime", cap: 99, record: "9" }), /Right<\/b> on 3 of them and on 100 smaller ones\. The other 97 are too large/],
  [tried("erdos-straus", longer("erdos-straus"), "5"), /Right.*4\/5 = 1\/2 \+ 1\/4 \+ 1\/20/s],
  [tried("erdos-straus", OTHER, "5"), /Can’t tell.*4\/5 = 1\/2 \+ 1\/5 \+ 1\/10\. A proved program answers 4\/5 = 1\/2 \+ 1\/4 \+ 1\/20, but there can be more/s],
  [tried("erdos-straus", OTHER, null), /Can’t tell.*as a proved program does on \d+ of \d+ inputs/s],
]) { assert.match(html, expected); assert.ok(!/<img>|undefined|NaN|\[object/.test(html), html); }

// "How it works" says that a whole interpreter takes less than 50 lines.
assert.ok(read("scripts/scheme.py").split('"""')[2].split("\n").filter((l) => l.trim()).length < 50);

// Colors never change a program: without its tags, the painted text is the text.
const unpainted = (html) => html.replace(/<\/?span[^>]*>/g, "");
for (const p of problems) assert.equal(unpainted(scheme(reference(p.id))), esc(reference(p.id)), p.id);
for (const text of ["", "(define (f x) \"<img>", "; <b>&\n)(\t12a -3 \"", "-- a\ndef x := scheme! \"(define (f x) 1)\" <-\n--"]) {
  assert.equal(unpainted(scheme(text)), esc(text));
  assert.equal(unpainted(lean(text)), esc(text));
}
assert.ok(scheme("(define (go n) (set! n 1))").includes('<span class="p-name">go</span>'));

// Every page ends with the license, also when the records do not load.
assert.match(read("site/index.html"), /<footer>[^]*AGPLv3\.0[^]*<\/footer>/);

// Every place that names the disk space for the setup names the same number.
const gigabytes = /SETUP_GB = (\d+)/.exec(read("scripts/site/agent_text.py"))[1];
for (const doc of ["CONTRIBUTING.md", "docs/submitting.md"]) assert.ok(read(doc).includes(`about ${gigabytes} GB`), doc);

// Every page renders: with empty boards, and with a submission on each problem.
const bare = { ...problems[0], id: "bare", title: "Another problem", initialRecord: "50" };
const all = [...problems, bare];
INPUTS.bare = INPUTS[problems[0].id];
const allWords = { ...words, bare: { ...words[problems[0].id], featured: false } };
const site = (withSubmission) => ({
  problems: all, words: allWords, url: "https://example.org/", closed: [], trial: true,
  ledgers: Object.fromEntries(all.map((p) => [p.id, withSubmission
    ? { problem: p.id, initialRecord: p.initialRecord, record: "1", issued: sub(p.initialRecord, "1"),
        balances: [{ account: "alice", points: sub(p.initialRecord, "1") }],
        submissions: [{ ...s("a", "alice", p.initialRecord, "1", sub(p.initialRecord, "1")), agent: "Claude <Code>", model: null, file: p.inputsRun ? "Submission.scm" : "Submission.lean", pr: "1", checkedBy: "abc",
          verdict: { lean: "Lean (version 4.37.0)", checkers: ["Lean 4.37.0 kernel", "con-ron (shipped with Lean 4.37.0)"], mathlib: "abc", heartbeats: 1, budget: 2,
            axioms: ["propext"], exportSha256: "00", exportRun: "https://github.com/x" } }] }
    : { problem: p.id, initialRecord: p.initialRecord, record: p.initialRecord, issued: "0",
        balances: [], submissions: [] }])),
  queue: { paused: false, perAccountPerDay: 10, waitDays: 3, count: 0, waiting: [] },
  setupGB: Number(gigabytes), dataCommit: "abc", repository: "ottojung/BetterBound",
});
const gh = (path) => `https://github.com/ottojung/BetterBound/${path}`;
const clean = (page, what) => assert.ok(page.html.length > 0 && !/undefined|NaN|\[object/.test(page.html), what);
for (const full of [false, true]) {
  const st = site(full);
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
      assert.ok(page.html.includes(`data/programs/${p.id}/a.scm`), p.id);
      for (const html of [page.html, submission(st, gh, p.id, "a").html]) {
        assert.ok(html.includes("with Claude &lt;Code&gt;") && html.includes(`${percent(p.initialRecord, "1")} lower`), p.id);
      }
    }
  }
  for (const p of all) {
    const html = problem(st, gh, p.id).html;
    assert.ok(html.includes(esc(allWords[p.id].start)) && html.includes(`programs/${p.id}.scm`), p.id);
  }
}

// Problems whose every input is run take a program alone, and their pages say how.
const few = problems.filter((p) => p.inputsRun > 0);
assert.ok(few.length && few.length < problems.length);
for (const p of problems) {
  const guide = submit(site(false), gh, p.id).html, page = problem(site(false), gh, p.id).html, one = submission(site(true), gh, p.id, "a").html;
  const program = p.inputsRun > 0;
  assert.equal(guide.includes(`submissions/${p.id}/your-folder-name/Submission.scm`), program, p.id);
  assert.equal(guide.includes("lake build"), !program, p.id);
  assert.equal(page.includes(`all ${p.inputsRun} possible inputs`), program, p.id);
  assert.equal(one.includes("Sent without a proof"), program, p.id);
}

// The trial is named while it lasts, and nowhere after it.
for (const trial of [true, false]) {
  const st = { ...site(false), trial };
  for (const page of [home(st), rules(st, gh), submit(st, gh, problems[0].id), submit(st, gh, few[0].id)]) assert.equal(/until the public launch|public launch\./i.test(page.html), trial, page.title);
}

// A closed board: its page has the records and says why it closed, and nothing invites
// anybody to beat it. No list, choice or count of the open problems has it.
{
  const st = site(true), p = problems[0], one = { ...st, problems: all.slice(1), closed: [
    { id: p.id, closedAt: "2027-01-02", why: "It <b>missed</b> a case.", next: problems[1].id, commit: "0".repeat(40), problem: p, words: words[p.id] }] };
  const page = problem(one, gh, p.id), text = page.html;
  clean(page, "closed");
  for (const part of ["closed on", "It &lt;b&gt;missed&lt;/b&gt; a case.", `#/problem/${problems[1].id}`, "alice", `blob/${"0".repeat(40)}/`, "How the record fell"]) assert.ok(text.includes(part), part);
  assert.ok(!/#\/submit|#\/agents|data-try|record to beat/.test(text));
  clean(submission(one, gh, p.id, "a"), "a submission on a closed board");
  const listed = catalog(one, "").html;
  assert.ok(listed.includes("Closed boards") && !catalog(st, "").html.includes("Closed boards"));
  assert.ok(!entries(one).some((e) => e.p.id === p.id) && !home(one).html.includes(`#/problem/${p.id}"`) && !submit(one, gh).html.includes(`value="${p.id}"`));
}

// The queue page: empty, paused, and every reason to wait. Text from pull requests is never markup.
const openedAt = "2026-12-24T17:00:00Z", waiting = ["its turn", "daily limit", "their check", "pause", "<img>"].map((waitingFor, i) =>
  ({ pr: 40 + i, account: "<img>", problem: [problems[0].id, "<img>", null][i % 3], id: "x", openedAt, waitingFor }));
for (const [paused, open] of [[false, []], [true, []], [false, waiting], [true, waiting]]) {
  const st = { ...site(false), queue: { paused, perAccountPerDay: 10, waitDays: 3, count: open.length * 300, waiting: open } };
  clean(queue(st, gh), "queue");
  assert.ok(!(queue(st, gh).html + line(st)).includes("<img>"));
}

// The catalog finds, narrows and orders problems, and its address keeps the choice.
const base = { ...words[problems[0].id], featured: false, first: false, topic: "Other", win: "program", rules: [] };
const list = entries({ ...site(false), problems: Array.from({ length: 60 }, (_, i) => ({ ...bare, id: `p${i}`, title: `Task ${i}` })),
  words: Object.fromEntries(Array.from({ length: 60 }, (_, i) => [`p${i}`, { ...base,
    ...{ 7: { featured: true, topic: "Sorting" }, 8: { topic: "Text", win: "proof" },
      10: { topic: "Primes", win: "both", rules: [{ name: "Tiny programs", text: "x" }] } }[i] }])),
  ledgers: Object.fromEntries(Array.from({ length: 60 }, (_, i) => [`p${i}`, i === 9 ? ledger : { ...ledger, submissions: [], balances: [] }])) });
const found = (query) => select(list, parse(query)).map((e) => e.p.id);
assert.equal(list[0].p.id, "p7");
assert.deepEqual(select(entries(site(false)), parse("proof=none")).map((e) => e.p.id).sort(), few.map((p) => p.id).sort());
assert.deepEqual(sample(list, 4).map((e) => e.p.id), ["p7", "p0", "p8", "p10"]);
assert.deepEqual(found("q=task+8"), ["p8"].concat(found("q=task+8").slice(1)));
assert.deepEqual(found("topic=Text"), ["p8"]);
assert.deepEqual(found("win=proof&q=nothing"), []);
assert.deepEqual([found("win=proof"), found("win=program").length, found("q=tiny")], [["p8", "p10"], 59, ["p10"]]);
assert.deepEqual([found("state=start").length, found("state=beaten")], [59, ["p9"]]);
assert.equal(found("sort=newest")[0], "p9");
assert.equal(found("sort=quiet").at(-1), "p9");
assert.equal(address(parse("topic=Two+words&q=")), "#/problems?topic=Two+words");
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

console.log("website checks passed");
