// One press of a Run button: the program is read, checked against the problem's
// limits and run, on one input or on many: all of them, where a problem has few,
// and otherwise some drawn at random. Then its answers are held against those of a
// program that is proved right, or given to one that says whether an answer is right. Used
// by worker.js and scripts/try-program.mjs.
import { read, size, uses, Refused } from "./scheme.js";
import { prepare, javascript, text, same, Fault, TooLarge } from "./run.js";
import { readInputs, write, Misread } from "./inputs.js";

const QUICK = 1e7; // steps that a proved program may take on one of the smaller inputs
class Slow extends Error {}

// How large an input is, to begin with the smallest.
const cells = (x) => (Array.isArray(x) ? x.reduce((sum, y) => sum + 1 + cells(y), 0) : 0);
const extent = (args) => (args.some(Array.isArray) ? cells(args) : args.reduce((sum, x) => sum + Number(x), 0));

const list = (names) => names.join(", ").replace(/, ([^,]*)$/, " or $1");

// What a problem and its program have to agree on, or the reason why the program cannot run.
function refusal(facts, takes, p, words) {
  const n = takes.length, main = p.at(-1), used = uses(p, facts.forbids);
  if (words > facts.maxSize) return `it has ${words.toLocaleString("en-US")} words, and this problem allows ${facts.maxSize.toLocaleString("en-US")}`;
  if (main.params.length !== n) return `its last procedure, ${main.name}, takes ${main.params.length} ${main.params.length === 1 ? "input" : "inputs"}, and this problem has ${n}`;
  if (used.length) return `this problem does not allow ${list(facts.forbids)}, and the program uses ${used.join(" and ")}`;
  return "";
}

// `facts` is the problem's entry in site/problems.json, or what is needed of it: id, maxSize,
// forbids, judge and sample, and `entry` its file in site/inputs. `proved` is the text of a program that is proved right, and
// `patience` the milliseconds that checking may take in all. `input` is what the visitor
// wrote, or null for every input, or `draws` random ones where there is no end to them.
// `report` is told { steps, done } now and then, and { checking } once only checking is left. The
// result is one of
//   { problem }                              the input is not one of this problem
//   { refused }                              why the program cannot run
//   { words, say, right, should, steps }     the run on one input. `right` is null if checking takes
//                                            too long. `should` is a right answer, or null
//   { words, done, steps, exact, checked, small }  the runs on all those inputs, steps added up;
//                                            exact if they are all there are. `checked` of the
//                                            answers are right, and those on `small` more, smaller inputs
//   { input, say, should } or { input, fault, limit }  the first of them that went wrong
//   { fault, limit }                         why the one run did not end: an error, or, with `limit`,
//                                            too much for this page
export function attempt({ facts, entry, program, proved, input, draws, patience }, report, random = Math.random) {
  let words, run, code, given = null;
  try {
    if (/\(define \((vector->number|number->vector) /.test(program.replace(/;[^\n]*/g, ""))) {
      return { refused: "it begins with the definitions of vector->number and number->vector that other Schemes need. Leave them out: the language has both" };
    }
    const p = read(program);
    words = size(p);
    const refused = refusal(facts, entry.takes, p, words);
    if (refused) return { refused };
    run = prepare(p);
    code = javascript(p);
    if (input !== null) given = readInputs(entry, facts.sample, input);
  } catch (e) {
    if (e instanceof Refused) return { refused: e.message };
    if (e instanceof Misread) return { problem: e.message };
    if (e instanceof TooLarge) return { fault: e.message, limit: true };
    throw e;
  }
  const model = read(proved), modelRun = prepare(model), judge = facts.judge && prepare(read(facts.judge));
  const isModel = code === javascript(model); // what is proved holds for this very program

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
      if (e instanceof Fault || e instanceof TooLarge) return { fault: e.message, limit: e instanceof TooLarge };
      throw e;
    }
  };
  // What a proved program says, or null if `enough` says so of its steps first.
  const known = (ask, args, enough) => {
    try {
      return ask(args, (steps) => { if (enough(steps)) throw new Slow(); }).answer;
    } catch (e) {
      if (e instanceof Slow || e instanceof TooLarge) return null;
      if (e instanceof Fault) return false; // a judge that stops does not say #t
      throw e;
    }
  };
  // Whether an answer is right, and a right one if it is not. `right` is null if that takes too long.
  const compare = (args, answer, enough) => {
    const verdict = judge && known(judge, [...args, answer], enough);
    if (judge && (verdict === null || verdict === true)) return { right: verdict };
    const model = known(modelRun, args, enough), should = model === null ? null : text(model);
    return { right: judge ? false : model === null ? null : same(answer, model), should };
  };
  const until = (ms) => { const end = performance.now() + ms; return () => performance.now() > end; };

  if (given) {
    const { answer, ...r } = once(given);
    if (r.fault) return { words, ...r };
    report({ checking: true });
    return { words, ...r, should: null, ...(isModel ? { right: true } : compare(given, answer, until(patience))) };
  }

  const every = entry.every?.(), result = { exact: Boolean(every), checked: 0, small: 0 };
  // From the smallest up: a wrong answer shows soon, and the comparing ends at the first input
  // that is too much for the proved program.
  const inputs = (every ?? Array.from({ length: draws }, () => entry.draw(random)))
    .map((args) => ({ args, size: extent(args) })).sort((a, b) => a.size - b.size);
  let left = isModel ? 0 : patience;
  for (const { args } of inputs) {
    const { answer, steps, say, fault, limit } = once(args);
    if (fault) return { input: write(args), fault, limit };
    total += steps;
    done++;
    if (left <= 0) continue;
    const start = performance.now(), { right, should } = compare(args, answer, until(left));
    left = right === null ? 0 : left - (performance.now() - start);
    if (right === false) return { input: write(args), say, should };
    if (right) result.checked++;
  }
  Object.assign(result, { words, done, steps: total });
  if (isModel) return { ...result, checked: done };
  report({ checking: true });
  // Then as many smaller inputs instead, drawn in the same way.
  const enough = until(patience);
  for (let share = 1 / 4; result.checked < done && result.small < draws && share > 1e-15 && !enough();) {
    const args = entry.draw(random, share), slow = (steps) => steps > QUICK;
    if (known(modelRun, args, slow) === null) { share /= 4; continue; }
    const { answer, say, fault, limit } = once(args);
    if (fault) return { input: write(args), fault, limit };
    const { right, should } = compare(args, answer, slow);
    if (right === null) { share /= 4; continue; }
    if (!right) return { input: write(args), say, should };
    result.small++;
  }
  return result;
}
