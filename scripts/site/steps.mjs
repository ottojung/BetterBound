// Checks that the website reads programs and counts steps exactly as Lean does.
//
//     node scripts/site/steps.mjs RUNS.jsonl
//
// Every line of the file is one run, made by a Lean tool, as JSON:
//
//     {"program": "(define ...", "inputs": "3 (vector 1 2)", "answer": "#(1 2)", "steps": 7}
//
// The answer is written as R5RS writes it, or it is "error" for a run that stops with one. A
// line for a text that is not a program has the reason as "refused" in place of the answer.
import { readFileSync } from "node:fs";
import { read, expressions, Refused } from "../../site/js/scheme.js";
import { prepare, written, Fault } from "../../site/js/run.js";

const file = process.argv[2];
if (!file) {
  console.error("usage: node scripts/site/steps.mjs RUNS.jsonl");
  process.exit(2);
}

function mine({ program, inputs }) {
  try {
    const run = prepare(read(program)), args = expressions(inputs).map((p) => prepare(p)([]).answer);
    const { answer, steps } = run(args);
    return { answer: written(answer), steps };
  } catch (e) {
    if (e instanceof Refused) return { refused: e.message };
    if (e instanceof Fault) return { answer: "error" };
    throw e;
  }
}

const seen = { answers: 0, errors: 0, refused: 0 };
let steps = 0, wrong = 0;
for (const line of readFileSync(file, "utf8").split("\n").filter(Boolean)) {
  const run = JSON.parse(line), r = mine(run);
  seen[run.refused !== undefined ? "refused" : run.answer === "error" ? "errors" : "answers"]++;
  if (r.refused !== run.refused || r.answer !== run.answer || (r.steps !== undefined && r.steps !== run.steps)) {
    if (++wrong <= 5) console.error(`${run.program}\non ${run.inputs}\n  Lean:    ${run.refused ?? `${run.answer}, ${run.steps} steps`}\n  website: ${r.refused ?? `${r.answer}, ${r.steps} steps`}\n`);
  }
  steps += r.steps || 0;
}
if (wrong || !seen.answers) {
  console.error(wrong ? `${wrong} runs come out differently` : "there are no runs in this file");
  process.exit(1);
}
console.log(`the website and Lean agree on ${seen.answers} runs with an answer, ${seen.errors} with an error `
  + `and ${seen.refused} texts that are no programs, ${steps.toLocaleString("en-US")} steps in all`);
