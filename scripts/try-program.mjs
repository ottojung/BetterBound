// Runs a program the way a problem's page does: on every input of a problem that
// has few of them, and on 100 random inputs of any other problem. Needs only Node.
//
//     node scripts/try-program.mjs PROBLEM FILE.scm
//
// Where every input is run, the average is the one that the checker will find. The answers
// are compared with those of the starting program, which is proved right. Where that is
// too slow for the usual inputs, smaller ones are compared.
import { readFileSync } from "node:fs";
import { attempt } from "../site/js/attempt.js";
import { alone } from "../site/js/scheme.js";

const [id, file] = process.argv.slice(2);
const p = JSON.parse(readFileSync(new URL("../site/problems.json", import.meta.url))).find((x) => x.id === id);
if (!p || !file) {
  console.error(id && !p ? `no problem is called ${id}` : "usage: node scripts/try-program.mjs PROBLEM FILE.scm");
  process.exit(2);
}
const proved = alone(readFileSync(new URL(`../site/programs/${id}.scm`, import.meta.url), "utf8"));
const r = attempt({ facts: p, program: readFileSync(file, "utf8"), proved, input: null, draws: 100, patience: 20000 }, () => {});
if (r.refused) console.log(`This program cannot run: ${r.refused}.`);
else if (r.input !== undefined) {
  console.log(`Wrong on the input ${r.input || "(empty)"}: ${r.fault || `the program answers ${r.say}. The right answer is ${r.should}.`}`);
} else {
  console.log(`Steps on average over ${r.exact ? `all ${r.done} inputs` : `${r.done} random inputs`}: ${r.steps / r.done}${r.exact ? `, exactly ${r.steps}/${r.done}` : ", an estimate"}.`);
  const compared = r.checked + r.small, smaller = r.small ? `${r.small} smaller ones` : "";
  console.log(r.other ? `It answers as the starting program does on ${compared - r.other} of ${compared} inputs. On the rest it may be right too: there can be more than one right answer.`
    : r.checked === r.done ? "Right on all of them."
    : compared ? `Right on ${[r.checked ? `${r.checked} of them` : "", smaller].filter(Boolean).join(" and on ")}. The rest are too large to check here.`
    : "Whether it is right cannot be told: checking takes too long for inputs this large.");
  console.log(`Its machine code has ${r.bytes.toLocaleString("en-US")} bytes, of ${p.sizeCap.toLocaleString("en-US")} at most.`);
}
process.exit(r.done ? 0 : 1);
