// Runs a program the way a problem's page does: on every input of a problem that
// has few of them, and on 100 random inputs of any other problem. Needs only Node.
//
//     node scripts/try-program.mjs PROBLEM program.scm
//     node scripts/try-program.mjs PROBLEM program.scm "INPUTS"
//
// The second form runs it on one input, written as on the page, such as "12 (+ 1 5)".
//
//     node scripts/try-program.mjs --proof PROBLEM program.scm > proof.lean
//
// On a problem whose every input is run, this writes the proof as well, and says what it found
// on the error output. Lean runs the program on all inputs again when it checks that proof.
//
// Where every input is run, the average is the one that the checker will find, and this says
// whether it beats the record. The answers
// are compared with those of the program that the board started with, which is proved right.
// Where that is too slow for the usual inputs, smaller ones are compared. That program comes from
// the records on GitHub, with curl; BB_DATA can name a folder with a copy of them. It ends with 0
// if nothing went wrong.
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { attempt } from "../site/js/attempt.js";
import { first } from "../site/js/board.js";
import { inputs } from "../site/js/inputs.js";
import { cmp, short } from "../site/js/num.js";
import { proofFor } from "../site/js/proof.js";

const MOST = 300000; // steps in all that Lean runs in a few minutes
const args = process.argv.slice(2), proof = args[0] === "--proof";
if (proof) args.shift();
const [id, file, input = null] = args;
const p = JSON.parse(readFileSync(new URL("../site/problems.json", import.meta.url))).find((x) => x.id === id);
if (!p || !file) {
  console.error(id && !p ? `no problem is called ${id}` : 'usage: node scripts/try-program.mjs [--proof] PROBLEM program.scm ["INPUTS"]');
  process.exit(2);
}
let program;
try { program = readFileSync(file, "utf8"); } catch (e) {
  console.error(e.code === "ENOENT" ? `There is no file ${file}.` : `The file ${file} cannot be read.`);
  process.exit(2);
}
const say = proof ? console.error : console.log;
const count = (n) => n.toLocaleString("en-US");
const RECORDS = "https://raw.githubusercontent.com/ottojung/BetterBound/data";
// A file of the records, or null if there is none.
function recorded(path) {
  try {
    return process.env.BB_DATA ? readFileSync(`${process.env.BB_DATA}/${path}`, "utf8")
      : execFileSync("curl", ["-sSfL", "--max-time", "30", `${RECORDS}/${path}`], { encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] });
  } catch (e) {
    if (e.code === "ENOENT" && process.env.BB_DATA || e.status === 22) return null; // 22 is what curl says of a 404
    throw e;
  }
}
// The program to compare with and the record, or null and the reason why there is none.
function start() {
  try {
    const ledger = JSON.parse(recorded(`problems/${id}/ledger.json`)), at = ledger && first(ledger);
    return at ? [recorded(`submissions/${id}/${at.id}/program.scm`), null, ledger.record] : [null, "Nobody has sent a program for this problem yet, so there is nothing to compare the answers with."];
  } catch { return [null, "The records on GitHub could not be read, so the answers are not compared with anything."]; }
}
const [proved, why, record] = start();
const r = attempt({ facts: p, entry: await inputs(id), program, proved, input, draws: 100, patience: 20000 }, () => {});
const wrong = () => `The program answers ${r.say}. The right answer is ${r.should}.`;
const where = r.at ? `line ${r.at.line}, column ${r.at.column}` : "";
// How the average does against the record, if there is one.
function against() {
  const shown = short(record).text, d = cmp(`${r.steps}/${r.done}`, record);
  if (!r.exact) return `The record, ${shown}, is the average that was proved. The real one can be lower.`;
  return d < 0 ? `That beats the record, ${shown}.` : `That ${d ? "does not beat" : "equals"} the record, ${shown}, so it would earn nothing.`;
}
const SEVERAL = "This problem can have more than one right answer";

if (r.problem) say(r.problem);
else if (r.refused) say(`This program cannot run${where && `. In ${where}`}: ${r.refused}.`);
else if (r.input !== undefined) say(`${r.limit ? "Stopped" : "Wrong"} on the input ${r.input}\n${r.fault ? `${r.fault}${where && ` That is in ${where}.`}` : wrong()}`);
else if (r.fault) say(r.limit ? r.fault : `The program stopped with an error${where && ` in ${where}`}. ${r.fault}`);
else if (input !== null) {
  say(`${count(r.steps)} ${r.steps === 1 ? "step" : "steps"} on this input.`);
  say(r.right ? `Right: ${r.say}` : r.right === false ? `Wrong. ${wrong()}` : `The answer is ${r.say}. ${why
    ?? (r.should ? `${SEVERAL}. The proved program says ${r.should}.` : "Checking that takes too long for an input this large.")}`);
} else {
  say(`Steps on average over ${r.exact ? `all ${r.done} inputs` : `${r.done} random inputs`}: ${r.steps / r.done}${r.exact ? `, exactly ${r.steps}/${r.done}` : ", an estimate"}.`);
  const smaller = r.small ? `${r.small} smaller ones` : "";
  say(why ?? (r.other ? `${SEVERAL}. On ${r.other} of these inputs the program says something else than the proved one, and this cannot tell whether that is right.`
    : r.checked === r.done ? "Right on all of them."
    : r.checked + r.small ? `Right on ${[r.checked ? `${r.checked} of them` : "", smaller].filter(Boolean).join(" and on ")}. The rest are too large to check here.`
    : "Whether it is right cannot be told: checking takes too long for inputs this large."));
  if (record) say(against());
}
if (r.words) say(`The program has ${count(r.words)} words, of ${count(p.maxSize)} at most.`);
let failed = r.problem || r.refused || r.fault || r.input !== undefined || r.right === false;
if (proof && !failed) {
  if (r.exact && r.steps <= MOST) console.log(proofFor(p, `${r.steps}/${r.done}`));
  else {
    failed = true;
    say(r.exact ? `That is more than ${count(MOST)} steps in all, too many for this proof. A program this slow needs another one.`
      : `${id} has too many inputs to run them all, so its proof.lean has to be written by hand.`);
  }
}
process.exit(failed ? 1 : 0);
