// Looks at real boards: whether the program that each started with does what the site says of the
// problem. Run: node scripts/site/test-boards.mjs DATA
// DATA is a folder with some boards of the data branch, such as test-data or what
// scripts/ci/some_boards.py makes.
import assert from "node:assert/strict";
import { existsSync, readFileSync, readdirSync } from "node:fs";
import { cmp } from "../../site/js/num.js";
import { first } from "../../site/js/board.js";
import { esc } from "../../site/js/text.js";
import { inputs, readInputs } from "../../site/js/inputs.js";
import { alone, read as program } from "../../site/js/scheme.js";
import { prepare, text } from "../../site/js/run.js";
import { attempt } from "../../site/js/attempt.js";
import { scheme } from "../../site/js/paint.js";

const root = new URL("../../", import.meta.url), data = process.argv[2];
const json = (path) => JSON.parse(readFileSync(path, "utf8"));
const problems = json(new URL("site/problems.json", root)), words = json(new URL("site/words.json", root));
const unpainted = (html) => html.replace(/<\/?span[^>]*>/g, "");

let seen = 0;
for (const id of readdirSync(`${data}/problems`)) {
  const p = problems.find((x) => x.id === id), ledger = json(`${data}/problems/${id}/ledger.json`);
  if (!p) continue; // its board is closed
  seen++;
  const at = first(ledger);
  assert.ok(at && at.points === "0", `${id}: the submission that the board starts from`);
  for (const s of ledger.submissions) assert.ok(existsSync(`${data}/submissions/${id}/${s.id}/r5rs.scm`), `${id}/${s.id}`);

  // A downloaded file is the comments, the two definitions and the program.
  const file = readFileSync(`${data}/submissions/${id}/${at.id}/r5rs.scm`, "utf8"), own = alone(file);
  assert.ok(!own.includes("number->vector n)\n  (if (< n 0)") && file.endsWith(own), id);
  assert.equal(alone(own), own, id);
  // Colors never change a program: without its tags, the painted text is the text.
  assert.equal(unpainted(scheme(file)), esc(file), id);

  // The examples on the problem's page say what the proved program answers, or, where another
  // answer can be right too, maybe one of those.
  const run = prepare(program(own)), entry = await inputs(id);
  for (const [asked, told] of words[id].examples) {
    const answer = text(run(readInputs(entry, p.sample, asked)).answer);
    assert.ok(told.replace(/, \S.*$/s, "") === answer || p.severalAnswers, `${id}: ${asked} gives ${answer}, not ${told}`);
  }
  const said = /For example, this prints (.*):\n/.exec(file)[1];
  assert.equal(text(run(readInputs(entry, p.sample, p.sample)).answer).replaceAll("(vector", "#(").replaceAll("#( ", "#("), said, `${id}: the answer to its sample`);

  // Where the checker runs every input, the page runs the same ones, so the averages are equal.
  if (p.inputsRun) {
    const r = attempt({ facts: p, entry, program: own, proved: own, input: null, draws: 1, patience: 1 }, () => {});
    assert.ok(r.exact && r.done === p.inputsRun && cmp(`${r.steps}/${r.done}`, at.bound) === 0, `${id}: ${JSON.stringify(r)}`);
  }
}
assert.ok(seen, "no boards");
console.log(`ok   ${seen} boards`);
