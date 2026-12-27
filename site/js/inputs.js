// The inputs of the problems, for trying a program on a problem's page. What is written about one
// problem is in site/inputs. Reading an input is the same for all of them: it is written in the
// language of the programs.
import { expressions, Refused } from "./scheme.js";
import { prepare, text, Fault, TooLarge } from "./run.js";

// A problem's file in site/inputs, from the same build as this one.
export const inputs = async (id) => (await import(`../inputs/${encodeURIComponent(id)}.js${new URL(import.meta.url).search}`)).default;

// What a visitor wrote is not an input of the problem, with the reason in a sentence.
export class Misread extends Error {}

/* Reading and writing, for every problem alike */

// What to write, in words: "two whole numbers from 0 to 15".
const NUMBERS = ["no", "one", "two", "three"];
export const how = ({ takes }) => (takes.length > 1 && takes.every((k) => k.many === takes[0].many)
  ? `${NUMBERS[takes.length]} ${takes[0].many}` : takes.map((k) => k.one).join(", then "));

export const write = (args) => args.map(text).join(" ");

// The inputs that somebody wrote, `12 (+ 1 5)` for 12 and 6, or a Misread. `sample` shows
// what they look like.
export function readInputs(entry, sample, source) {
  const n = entry.takes.length, misread = (why) => { throw new Misread(why); };
  const please = `Write ${how(entry)}, like this: ${sample}`;
  let args;
  try {
    args = expressions(source).map((p) => prepare(p)([]).answer);
    write(args); // a value that has no end is none
  } catch (e) {
    if (e instanceof Refused) {
      const why = e.message.replace(/ is not a name in scope$/, " is not a value. Values are numbers, #t, #f and vectors").replace(", and not a procedure defined above", "");
      misread(`This input cannot be read: ${why}. ${please}`);
    }
    if (e instanceof Fault) misread(`This input stops with an error. ${e.message}`);
    if (e instanceof TooLarge) misread("This input is too large for this page.");
    throw e;
  }
  if (args.length !== n) misread(`This problem has ${NUMBERS[n]} ${n === 1 ? "input" : "inputs"}, and you wrote ${NUMBERS[args.length] || args.length}. ${please}`);
  if (!entry.takes.every((k, i) => k.fits(args[i]))) misread(please);
  const wrong = entry.also(args);
  if (wrong) misread(wrong);
  return args;
}
