// Checks the website's arithmetic and its ranking. Run: node scripts/site/test.mjs
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { cmp, sub, ratio, short, axisLabel } from "../../site/js/num.js";
import { standings, holder, board } from "../../site/js/board.js";
import { tape } from "../../site/js/tape.js";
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

// Names are data, never markup.
const evil = { ...ledger, balances: [{ account: "<img>", points: "1" }], submissions: [s("a", "<img>", "10", "9", "1")] };
assert.ok(!(board(evil) + tape({ id: "p", title: "t" }, evil)).includes("<img>"));

// The hand-written words name problems that exist, and give each what the catalog needs.
const read = (path) => readFileSync(new URL(path, root), "utf8");
const problems = JSON.parse(read("site/problems.json")), words = JSON.parse(read("site/words.json"));
for (const [id, w] of Object.entries(words)) {
  assert.ok(problems.some((p) => p.id === id), id);
  assert.ok(w.topic && w.win in WINS, `${id} needs a topic and a win`);
  if (w.limit) assert.ok(w.note, `${id} has a limit without an explanation`);
  if (w.example) assert.ok(existsSync(new URL(`test-submissions/${w.example.path}/Submission.lean`, root)), id);
}
for (const win of ["program", "proof"]) assert.equal(Object.values(words).filter((w) => w.featured && w.win === win).length, 1, `one front page example of ${win}`);

// Every page ends with the license, also when the records do not load.
assert.match(read("site/index.html"), /<footer>[^]*AGPLv3\.0[^]*<\/footer>/);

// Every place that names the disk space for the setup names the same number.
const gigabytes = /SETUP_GB = (\d+)/.exec(read("scripts/site/agent_text.py"))[1];
for (const doc of ["CONTRIBUTING.md", "docs/submitting.md"]) assert.ok(read(doc).includes(`about ${gigabytes} GB`), doc);

// Every page renders: with empty boards, with a submission on each problem, and
// with a problem that has no starting program and no words of its own.
const bare = { ...problems[0], id: "bare", title: "A problem without a program", initialRecord: "50", reference: false };
const all = [...problems, bare];
const site = (withSubmission) => ({
  problems: all, words, url: "https://example.org/",
  ledgers: Object.fromEntries(all.map((p) => [p.id, withSubmission
    ? { problem: p.id, initialRecord: p.initialRecord, record: "1", issued: sub(p.initialRecord, "1"),
        balances: [{ account: "alice", points: sub(p.initialRecord, "1") }],
        submissions: [{ ...s("a", "alice", p.initialRecord, "1", sub(p.initialRecord, "1")), pr: "1", checkedBy: "abc",
          verdict: { lean: "Lean (version 4.37.0)", checkers: ["Lean 4.37.0 kernel", "con-ron (shipped with Lean 4.37.0)"], mathlib: "abc", heartbeats: 1, budget: 2,
            axioms: ["propext"], exportSha256: "00", exportRun: "https://github.com/x" } }] }
    : { problem: p.id, initialRecord: p.initialRecord, record: p.initialRecord, issued: "0",
        balances: [], submissions: [] }])),
  queue: { paused: false, perAccountPerDay: 10, waiting: [] }, held: [],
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
    assert.ok(page.html.includes(esc(p.title)) && page.html.replaceAll("<wbr>", "").includes(`https://example.org/agents/${p.id}.txt`), p.id);
    clean(submit(st, gh, p.id), p.id);
    clean(agents(st, gh, p.id), p.id);
    if (full) {
      clean(submission(st, gh, p.id, "a"), p.id);
      assert.ok(submission(st, gh, p.id, "a").html.includes("and again by con-ron"), p.id);
      assert.ok(page.html.includes(`data/programs/${p.id}/a.scm`), p.id);
    }
  }
  assert.equal(problem(st, gh, "bare").html.includes("Why there is no program yet"), !full);
}

// The queue page: empty, paused, and every reason to wait; and a result that waits for a person. Text from pull requests is never markup.
const openedAt = "2026-12-24T17:00:00Z", waiting = ["its turn", "daily limit", "the checker", "pause", "<img>"].map((waitingFor, i) =>
  ({ pr: 40 + i, account: "<img>", problem: [problems[0].id, "<img>", null][i % 3], id: "x", openedAt, waitingFor }));
for (const [paused, open] of [[false, []], [true, []], [false, waiting], [true, waiting]]) {
  const st = { ...site(false), queue: { paused, perAccountPerDay: 10, waiting: open },
    held: open.length ? [{ problem: problems[0].id, id: "x", account: "<img>", pr: "9", heldAt: openedAt }] : [] };
  assert.equal(problem(st, gh, problems[0].id).html.includes("A result waits for a person"), open.length > 0);
  clean(queue(st, gh), "queue");
  assert.ok(!(queue(st, gh).html + line(st)).includes("<img>"));
}

// The catalog finds, narrows and orders problems, and its address keeps the choice.
const list = entries({ ...site(false), problems: Array.from({ length: 60 }, (_, i) => ({ ...bare, id: `p${i}`, title: `Task ${i}`, reference: i === 7 })),
  words: { p7: { featured: true, topic: "Sorting", win: "program" }, p8: { topic: "Text", win: "proof" }, p10: { topic: "Primes", win: "both", limit: "Tiny programs", note: "x" } },
  ledgers: Object.fromEntries(Array.from({ length: 60 }, (_, i) => [`p${i}`, i === 9 ? ledger : { ...ledger, submissions: [], balances: [] }])) });
const found = (query) => select(list, parse(query)).map((e) => e.p.id);
assert.equal(list[0].p.id, "p7");
assert.deepEqual(sample(list, 4).map((e) => e.p.id), ["p7", "p0", "p8", "p10"]);
assert.deepEqual(found("q=task+8"), ["p8"].concat(found("q=task+8").slice(1)));
assert.deepEqual(found("topic=Text"), ["p8"]);
assert.deepEqual(found("win=proof&q=nothing"), []);
assert.deepEqual([found("win=proof"), found("win=program").length, found("q=tiny")], [["p8", "p10"], 59, ["p10"]]);
assert.deepEqual([found("state=start"), found("state=beaten"), found("state=open").length], [["p7"], ["p9"], 58]);
assert.equal(found("sort=newest")[0], "p9");
assert.equal(found("sort=quiet").at(-1), "p9");
assert.equal(address(parse("topic=Two+words&q=")), "#/problems?topic=Two+words");
console.log("website checks passed");
