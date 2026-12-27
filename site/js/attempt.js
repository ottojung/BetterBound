// One press of a Run button: the program is read, checked against the problem's
// limits and run, on one input or on many: all of them, where a problem has few,
// and otherwise some drawn at random. Then its answers are held against those of a
// program that is proved right. Used by worker.js and scripts/try-program.mjs.
import { read, odd, place, size, uses, Refused } from "./scheme.js";
import { prepare, culprit, javascript, text, same, Fault, TooLarge } from "./run.js";
import { readInputs, write, Misread } from "./inputs.js";

const QUICK = 1e7; // steps that a proved program may take on one of the smaller inputs
class Slow extends Error {}

// How large an input is, to begin with the smallest.
const cells = (x) => (Array.isArray(x) ? x.reduce((sum, y) => sum + 1 + cells(y), 0) : 0);
const extent = (args) => (args.some(Array.isArray) ? cells(args) : args.reduce((sum, x) => sum + Number(x), 0));

const list = (names) => names.join(", ").replace(/, ([^,]*)$/, " or $1");

// A character that no program may hold. Lean says the same with the character's number.
const strange = (character) => `${/[\p{Z}\p{C}\p{M}]/u.test(character) ? "an unusual space or an invisible character" : `the character ${character}`} cannot be in a program. `
  + "Use only plain English letters, digits and the signs of an English keyboard, also in comments";

// What a problem and its program have to agree on, or the reason why the program cannot run.
function refusal(facts, takes, p, words) {
  const n = takes.length, main = p.at(-1), used = uses(p, facts.forbids);
  if (words > facts.maxSize) return `it has ${words.toLocaleString("en-US")} words, and this problem allows ${facts.maxSize.toLocaleString("en-US")}`;
  if (main.params.length !== n) return `its last procedure, ${main.name}, takes ${main.params.length} ${main.params.length === 1 ? "input" : "inputs"}, and this problem has ${n}`;
  if (used.length) return `this problem does not allow ${list(facts.forbids)}, and the program uses ${used.join(" and ")}`;
  return "";
}

// `facts` is the problem's entry in site/problems.json, or what is needed of it: id, maxSize,
// forbids, severalAnswers and sample, and `entry` its file in site/inputs. `proved` is the text of a
// program that is proved right, or null if nobody has sent one yet, and `patience` the milliseconds
// that checking may take in all. `input` is what the visitor
// wrote, or null for every input, or `draws` random ones where there is no end to them.
// `report` is told { steps, done } now and then, and { checking } once only checking is left. The
// result is one of
//   { problem }                              the input is not one of this problem
//   { refused, at }                          why the program cannot run
//   { words, say, right, should, steps }     the run on one input. `should` is a right answer, or
//                                            null if there is none to compare with or it takes too
//                                            long. `right` is null if that leaves it open
//   { words, done, steps, exact, checked, small, other }  the runs on all those inputs, steps added up;
//                                            exact if they are all there are. `checked` of the
//                                            answers are right, and those on `small` more, smaller inputs.
//                                            `other` are not the ones of the proved program, on a
//                                            problem where another answer can be right too
//   { input, say, should } or { input, fault, limit, at }  the first of them that went wrong
//   { fault, limit, at }                     why the one run did not end: an error, or, with `limit`,
//                                            too much for this page
// `at` is the place in the program, { line, column, from, to }, or null if there is none to name.
export function attempt({ facts, entry, program, proved, input, draws, patience }, report, random = Math.random) {
  let words, p, run, code, given = null;
  const bad = odd(program);
  if (bad) return { refused: strange(bad.character), at: place(program, bad.at) };
  try {
    if (/\(define \((vector->number|number->vector) /.test(program.replace(/;[^\n]*/g, ""))) {
      return { refused: "it begins with the definitions of vector->number and number->vector that other Schemes need. Leave them out: the language has both", at: null };
    }
    p = read(program);
    words = size(p);
    const refused = refusal(facts, entry.takes, p, words);
    if (refused) return { refused, at: null };
    run = prepare(p);
    code = javascript(p);
    if (input !== null) given = readInputs(entry, facts.sample, input);
  } catch (e) {
    if (e instanceof Refused) return e.at ? { refused: e.why, at: place(program, e.at) } : { refused: e.message, at: null };
    if (e instanceof Misread) return { problem: e.message };
    if (e instanceof TooLarge) return { fault: e.message, limit: true, at: null };
    throw e;
  }
  const model = proved === null ? null : read(proved), modelRun = model && prepare(model);
  const isModel = model !== null && code === javascript(model); // what is proved holds for this very program

  let done = 0, total = 0, told = performance.now();
  const tick = (steps) => {
    const now = performance.now();
    if (now - told > 100) { told = now; report({ steps: total + steps, done }); }
  };
  const once = (args) => {
    try {
      const { answer, steps } = run(args, tick);
      return { answer, steps, say: text(answer) };
    } catch (e) {
      if (e instanceof TooLarge) return { fault: e.message, limit: true, at: null };
      if (!(e instanceof Fault)) throw e;
      const enough = until(patience), op = culprit(p, args, () => { if (enough()) throw new Slow(); });
      return { fault: e.message, limit: false, at: op && place(program, op.at) };
    }
  };
  // What the proved program says, or null if `enough` says so of its steps first.
  const known = (args, enough) => {
    if (!modelRun) return null;
    try {
      return modelRun(args, (steps) => { if (enough(steps)) throw new Slow(); }).answer;
    } catch (e) {
      if (e instanceof Slow || e instanceof TooLarge) return null;
      throw e;
    }
  };
  // Whether an answer is right, as far as the proved program tells, and what that one says.
  const compare = (args, answer, enough) => {
    const model = known(args, enough);
    if (model === null) return { right: null, should: null };
    return { right: same(answer, model) || (facts.severalAnswers ? null : false), should: text(model) };
  };
  const until = (ms) => { const end = performance.now() + ms; return () => performance.now() > end; };

  if (given) {
    const { answer, ...r } = once(given);
    if (r.fault) return { words, ...r };
    report({ checking: true });
    return { words, ...r, should: null, ...(isModel ? { right: true } : compare(given, answer, until(patience))) };
  }

  const every = entry.every?.(), result = { exact: Boolean(every), checked: 0, small: 0, other: 0 };
  // From the smallest up: a wrong answer shows soon, and the comparing ends at the first input
  // that is too much for the proved program.
  const inputs = (every ?? Array.from({ length: draws }, () => entry.draw(random)))
    .map((args) => ({ args, size: extent(args) })).sort((a, b) => a.size - b.size);
  let left = isModel || !model ? 0 : patience;
  for (const { args } of inputs) {
    const { answer, steps, say, fault, limit, at } = once(args);
    if (fault) return { input: write(args), fault, limit, at };
    total += steps;
    done++;
    if (left <= 0) continue;
    const start = performance.now(), { right, should } = compare(args, answer, until(left));
    left = should === null ? 0 : left - (performance.now() - start);
    if (right === false) return { input: write(args), say, should };
    if (right) result.checked++;
    else if (should !== null) result.other++;
  }
  Object.assign(result, { words, done, steps: total });
  if (isModel || !model) return { ...result, checked: isModel ? done : 0 };
  report({ checking: true });
  // Then as many smaller inputs instead, drawn in the same way.
  const enough = until(patience);
  for (let share = 1 / 4; result.checked + result.other < done && result.small < draws && share > 1e-15 && !enough();) {
    const args = entry.draw(random, share), slow = (steps) => steps > QUICK;
    if (known(args, slow) === null) { share /= 4; continue; }
    const { answer, say, fault, limit, at } = once(args);
    if (fault) return { input: write(args), fault, limit, at };
    const { right, should } = compare(args, answer, slow);
    if (should === null) { share /= 4; continue; }
    if (right === false) return { input: write(args), say, should };
    if (right) result.small++;
    else share /= 4;
  }
  return result;
}
