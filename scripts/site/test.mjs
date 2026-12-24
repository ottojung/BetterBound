// Checks the website's arithmetic and its ranking. Run: node scripts/site/test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { cmp, sub, ratio, short } from "../../site/js/num.js";
import { standings, holder, board, podium } from "../../site/js/board.js";
import { tape } from "../../site/js/tape.js";
import { home, problem, submission } from "../../site/js/views.js";
import { how, submit } from "../../site/js/guide.js";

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
assert.ok(!podium(ledger).includes("bob"));
assert.equal(standings({ ...ledger, balances: [{ account: "x", points: "1/2" }, { account: "y", points: "2/4" }, { account: "z", points: "1/4" }] })
  .map((r) => r.rank).join(), "1,1,3");

// Names are data, never markup.
const evil = { ...ledger, balances: [{ account: "<img>", points: "1" }], submissions: [s("a", "<img>", "10", "9", "1")] };
assert.ok(!(board(evil) + tape({ id: "p", title: "t" }, evil)).includes("<img>"));

// The site's plain words only name problems that exist.
const ids = JSON.parse(readFileSync(new URL("site/problems.json", root))).map((p) => p.id);
for (const id of Object.keys(JSON.parse(readFileSync(new URL("site/words.json", root))))) assert.ok(ids.includes(id), id);
// Every page renders, with empty boards and with a submission on each problem.
const problems = JSON.parse(readFileSync(new URL("site/problems.json", root)));
const site = (withSubmission) => ({
  problems,
  words: JSON.parse(readFileSync(new URL("site/words.json", root))),
  references: Object.fromEntries(problems.filter((p) => p.reference).map((p) =>
    [p.id, readFileSync(new URL(`site/programs/${p.id}.scm`, root), "utf8")])),
  ledgers: Object.fromEntries(problems.map((p) => [p.id, withSubmission
    ? { problem: p.id, initialRecord: p.initialRecord, record: "1", issued: sub(p.initialRecord, "1"),
        balances: [{ account: "alice", points: sub(p.initialRecord, "1") }],
        submissions: [{ ...s("a", "alice", p.initialRecord, "1", sub(p.initialRecord, "1")), pr: "1",
          checkedBy: "abc", scheme: "(define (f x) x)",
          verdict: { lean: "Lean (version 4.34.0)", mathlib: "abc", heartbeats: 1, budget: 2,
            axioms: ["propext"], exportSha256: "00", exportRun: "https://github.com/x" } }] }
    : { problem: p.id, initialRecord: p.initialRecord, record: p.initialRecord, issued: "0",
        balances: [], submissions: [] }])),
  dataCommit: "abc", repository: "ottojung/BetterBound",
});
const gh = (path) => `https://github.com/ottojung/BetterBound/${path}`;
for (const full of [false, true]) {
  const st = site(full);
  for (const page of [home(st), how(st, gh)]) assert.ok(page.html.length > 0);
  for (const p of problems) {
    assert.ok(problem(st, gh, p.id).html.includes(p.title), p.id);
    assert.ok(submit(st, gh, p.id).html.length > 0, p.id);
    if (full) assert.ok(submission(st, gh, p.id, "a").html.includes("(define (f x) x)"), p.id);
  }
}
console.log("website checks passed");
