// Runs a program the way a problem's page does: on every input of a problem that
// has few of them, and on 100 random inputs of any other problem. Needs only Node.
//
//     node scripts/try-program.mjs PROBLEM FILE.scm
//
// Where every input is run, the average is the one that the checker will find.
import { readFileSync } from "node:fs";
import { attempt } from "../site/js/attempt.js";

const [id, file] = process.argv.slice(2);
const p = JSON.parse(readFileSync(new URL("../site/problems.json", import.meta.url))).find((x) => x.id === id);
if (!p || !file) {
  console.error(id && !p ? `no problem is called ${id}` : "usage: node scripts/try-program.mjs PROBLEM FILE.scm");
  process.exit(2);
}
const r = attempt({ problem: id, sizeCap: p.sizeCap, program: readFileSync(file, "utf8"), input: null, draws: 100 }, () => {});
if (r.refused) console.log(`This program cannot run: ${r.refused}.`);
else if (r.input !== undefined) {
  console.log(`Wrong on the input ${r.input || "(empty)"}: ${r.fault || `the program answers ${r.say}.${r.should ? ` The right answer is ${r.should}.` : ""}`}`);
} else {
  console.log(`Right on ${r.exact ? `all ${r.done} inputs` : `${r.done} random inputs`}. Steps on average: ${r.steps / r.done}${r.exact ? `, exactly ${r.steps}/${r.done}` : ", an estimate"}.`);
  console.log(`Its machine code has ${r.bytes.toLocaleString("en-US")} bytes, of ${p.sizeCap.toLocaleString("en-US")} at most.`);
}
process.exit(r.done ? 0 : 1);
