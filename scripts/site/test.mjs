// Checks the website's arithmetic and its ranking. Run: node scripts/site/test.mjs
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { cmp, sub, ratio, short, percent, axisLabel } from "../../site/js/num.js";
import { standings, holder, board } from "../../site/js/board.js";
import { tape } from "../../site/js/tape.js";
import { steps } from "../../site/js/steps.js";
import { home, problem, submission } from "../../site/js/views.js";
import { how, submit } from "../../site/js/guide.js";
import { support } from "../../site/js/support.js";
import { queue, line } from "../../site/js/queue.js";
import { agents } from "../../site/js/agents.js";
import { catalog, entries, sample, select, parse, address, WINS } from "../../site/js/catalog.js";
import { esc } from "../../site/js/text.js";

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
  balances: [{ account: "alice", points: "2" }, { account: "bob", points: "0" },
    { account: "carol", points: "1/2" }, { account: "dave", points: "3/2" }],
};
assert.deepEqual(standings(ledger).map((r) => [r.rank, r.account]), [[1, "alice"], [2, "dave"], [3, "carol"], [4, "bob"]]);
assert.equal(holder(ledger).id, "e");
assert.equal(standings({ ...ledger, balances: [{ account: "x", points: "1/2" }, { account: "y", points: "2/4" }, { account: "z", points: "1/4" }] })
  .map((r) => r.rank).join(), "1,1,3");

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
assert.ok(board(named).includes("2 cuts, the last one 14.3% lower, <time") && !board(ledger).includes("with "));

// Every problem is represented the same way: the registry gives each the same
// fields, and the hand-written words give each the same fields, every one filled.
// Only the front page's choice of examples (featured, first) singles problems out.
const read = (path) => readFileSync(new URL(path, root), "utf8");
const problems = JSON.parse(read("site/problems.json")), words = JSON.parse(read("site/words.json"));
const FIELDS = ["budget", "id", "initialRecord", "inputsRun", "module", "problemConst", "sizeCap", "summary", "title"];
const WORDS = ["by", "example", "examples", "featured", "first", "hint", "likely", "plain", "rules", "start", "topic", "win"];
for (const p of problems) assert.deepEqual(Object.keys(p).sort(), FIELDS, `${p.id}: the registry's fields`);
assert.deepEqual(Object.keys(words).sort(), problems.map((p) => p.id).sort(), "words for exactly the registry's problems");
for (const p of problems) assert.ok(existsSync(new URL(`site/programs/${p.id}.scm`, root)), `${p.id}: its reference program's file`);
for (const [id, w] of Object.entries(words)) {
  assert.deepEqual(Object.keys(w).sort(), WORDS, `${id}: the words' fields`);
  for (const k of ["by", "topic", "plain", "likely", "start", "hint"]) assert.ok(typeof w[k] === "string" && w[k], `${id}: ${k}`);
  assert.ok(w.win in WINS && typeof w.featured === "boolean" && typeof w.first === "boolean", id);
  assert.ok(w.examples.length && w.rules.every((r) => r.name && r.text), id);
  assert.ok(existsSync(new URL(`test-submissions/${w.example.path}`, root)) && w.example.text, id);
}
for (const win of ["program", "proof"]) assert.equal(Object.values(words).filter((w) => w.featured && w.win === win).length, 1, `one front page example of ${win}`);

// Every page ends with the license, also when the records do not load.
assert.match(read("site/index.html"), /<footer>[^]*AGPLv3\.0[^]*<\/footer>/);

// Every place that names the disk space for the setup names the same number.
const gigabytes = /SETUP_GB = (\d+)/.exec(read("scripts/site/agent_text.py"))[1];
for (const doc of ["CONTRIBUTING.md", "docs/submitting.md"]) assert.ok(read(doc).includes(`about ${gigabytes} GB`), doc);

// Every page renders: with empty boards, and with a submission on each problem.
const bare = { ...problems[0], id: "bare", title: "Another problem", initialRecord: "50" };
const all = [...problems, bare];
const allWords = { ...words, bare: { ...words[problems[0].id], featured: false } };
const site = (withSubmission) => ({
  problems: all, words: allWords, url: "https://example.org/",
  ledgers: Object.fromEntries(all.map((p) => [p.id, withSubmission
    ? { problem: p.id, initialRecord: p.initialRecord, record: "1", issued: sub(p.initialRecord, "1"),
        balances: [{ account: "alice", points: sub(p.initialRecord, "1") }],
        submissions: [{ ...s("a", "alice", p.initialRecord, "1", sub(p.initialRecord, "1")), agent: "Claude <Code>", model: null, file: p.inputsRun ? "Submission.scm" : "Submission.lean", pr: "1", checkedBy: "abc",
          verdict: { lean: "Lean (version 4.37.0)", checkers: ["Lean 4.37.0 kernel", "con-ron (shipped with Lean 4.37.0)"], mathlib: "abc", heartbeats: 1, budget: 2,
            axioms: ["propext"], exportSha256: "00", exportRun: "https://github.com/x" } }] }
    : { problem: p.id, initialRecord: p.initialRecord, record: p.initialRecord, issued: "0",
        balances: [], submissions: [] }])),
  queue: { paused: false, perAccountPerDay: 10, waiting: [] },
  setupGB: Number(gigabytes), dataCommit: "abc", repository: "ottojung/BetterBound",
});
const gh = (path) => `https://github.com/ottojung/BetterBound/${path}`;
const clean = (page, what) => assert.ok(page.html.length > 0 && !/undefined|NaN|\[object/.test(page.html), what);
for (const full of [false, true]) {
  const st = site(full);
  for (const [what, page] of Object.entries({ home: home(st), how: how(st, gh), catalog: catalog(st, ""), agents: agents(st, gh), support: support(st, gh) })) clean(page, what);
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
      assert.ok(submission(st, gh, p.id, "a").html.includes("and again by con-ron"), p.id);
      assert.ok(page.html.includes(`data/programs/${p.id}/a.scm`), p.id);
      for (const html of [page.html, submission(st, gh, p.id, "a").html]) {
        assert.ok(html.includes("with Claude &lt;Code&gt;") && /Nobody checks/.test(html) && html.includes(`${percent(p.initialRecord, "1")} lower`), p.id);
      }
    }
  }
  for (const p of all) {
    const html = problem(st, gh, p.id).html;
    assert.ok(html.includes(esc(allWords[p.id].start)) && html.includes(`programs/${p.id}.scm`), p.id);
  }
}

// Problems whose every input is run take a program alone, and their pages say how.
const alone = problems.filter((p) => p.inputsRun > 0);
assert.ok(alone.length && alone.length < problems.length);
for (const p of problems) {
  const guide = submit(site(false), gh, p.id).html, page = problem(site(false), gh, p.id).html, one = submission(site(true), gh, p.id, "a").html;
  const program = p.inputsRun > 0;
  assert.equal(guide.includes(`submissions/${p.id}/your-folder-name/Submission.scm`), program, p.id);
  assert.equal(guide.includes("lake build"), !program, p.id);
  assert.equal(page.includes(`all ${p.inputsRun} possible inputs`), program, p.id);
  assert.equal(one.includes("It came without a proof"), program, p.id);
}

// The queue page: empty, paused, and every reason to wait. Text from pull requests is never markup.
const openedAt = "2026-12-24T17:00:00Z", waiting = ["its turn", "daily limit", "the checker", "pause", "<img>"].map((waitingFor, i) =>
  ({ pr: 40 + i, account: "<img>", problem: [problems[0].id, "<img>", null][i % 3], id: "x", openedAt, waitingFor }));
for (const [paused, open] of [[false, []], [true, []], [false, waiting], [true, waiting]]) {
  const st = { ...site(false), queue: { paused, perAccountPerDay: 10, waiting: open } };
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
assert.deepEqual(select(entries(site(false)), parse("proof=none")).map((e) => e.p.id).sort(), alone.map((p) => p.id).sort());
assert.deepEqual(sample(list, 4).map((e) => e.p.id), ["p7", "p0", "p8", "p10"]);
assert.deepEqual(found("q=task+8"), ["p8"].concat(found("q=task+8").slice(1)));
assert.deepEqual(found("topic=Text"), ["p8"]);
assert.deepEqual(found("win=proof&q=nothing"), []);
assert.deepEqual([found("win=proof"), found("win=program").length, found("q=tiny")], [["p8", "p10"], 59, ["p10"]]);
assert.deepEqual([found("state=start").length, found("state=beaten")], [59, ["p9"]]);
assert.equal(found("sort=newest")[0], "p9");
assert.equal(found("sort=quiet").at(-1), "p9");
assert.equal(address(parse("topic=Two+words&q=")), "#/problems?topic=Two+words");
console.log("website checks passed");
