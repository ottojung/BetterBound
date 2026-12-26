// Runs a program the way a problem's page does: on every input of a problem that
// has few of them, and on 100 random inputs of any other problem. Needs only Node.
//
//     node scripts/try-program.mjs PROBLEM program.scm
//     node scripts/try-program.mjs PROBLEM program.scm "INPUTS"
//
// The second form runs it on one input, written as on the page, such as "12 (+ 1 5)".
//
// Where every input is run, the average is the one that the checker will find. The answers
// are compared with those of the starting program, which is proved right, or given to a
// program that is proved to tell right answers from wrong ones. Where that is too slow for the
// usual inputs, smaller ones are compared. It ends with 0 if nothing went wrong.
import { readFileSync } from "node:fs";
import { attempt } from "../site/js/attempt.js";
import { alone } from "../site/js/scheme.js";

const [id, file, input = null] = process.argv.slice(2);
const p = JSON.parse(readFileSync(new URL("../site/problems.json", import.meta.url))).find((x) => x.id === id);
if (!p || !file) {
  console.error(id && !p ? `no problem is called ${id}` : 'usage: node scripts/try-program.mjs PROBLEM program.scm ["INPUTS"]');
  process.exit(2);
}
const count = (n) => n.toLocaleString("en-US");
const proved = alone(readFileSync(new URL(`../site/programs/${id}.scm`, import.meta.url), "utf8"));
const r = attempt({ facts: p, program: readFileSync(file, "utf8"), proved, input, draws: 100, patience: 20000 }, () => {});
const wrong = () => `the program answers ${r.say}.${r.should ? ` ${p.judge ? "A" : "The"} right answer is ${r.should}.` : ""}`;

if (r.problem) console.log(r.problem);
else if (r.refused) console.log(`This program cannot run: ${r.refused}.`);
else if (r.input !== undefined) console.log(`${r.limit ? "Stopped" : "Wrong"} on the input ${r.input}\n${r.fault || wrong()}`);
else if (r.fault) console.log(r.limit ? r.fault : `The program stopped with an error. ${r.fault}`);
else if (input !== null) {
  console.log(`${count(r.steps)} ${r.steps === 1 ? "step" : "steps"} on this input.`);
  console.log(r.right ? `Right: ${r.say}` : r.right === false ? `Wrong: ${wrong()}` : `The answer is ${r.say}. Checking that takes too long for an input this large.`);
} else {
  console.log(`Steps on average over ${r.exact ? `all ${r.done} inputs` : `${r.done} random inputs`}: ${r.steps / r.done}${r.exact ? `, exactly ${r.steps}/${r.done}` : ", an estimate"}.`);
  const smaller = r.small ? `${r.small} smaller ones` : "";
  console.log(r.checked === r.done ? "Right on all of them."
    : r.checked + r.small ? `Right on ${[r.checked ? `${r.checked} of them` : "", smaller].filter(Boolean).join(" and on ")}. The rest are too large to check here.`
    : "Whether it is right cannot be told: checking takes too long for inputs this large.");
}
if (r.words) console.log(`The program has ${count(r.words)} words, of ${count(p.maxSize)} at most.`);
process.exit(r.problem || r.refused || r.fault || r.input !== undefined || r.right === false ? 1 : 0);
