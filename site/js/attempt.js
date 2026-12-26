// One press of a Run button: the program is read, checked against the problem's
// limits and run, on one input or on many: all of them, where a problem has few,
// and otherwise some drawn at random. Then its answers are held against those of a
// program that is proved right. Used by worker.js and scripts/try-program.mjs.
import { read, translate, size, uses, Refused } from "./scheme.js";
import { prepare, javascript, Fault, TooLarge } from "./machine.js";
import { INPUTS } from "./inputs.js";

const QUICK = 1e7; // steps that the proved program may take on one of the smaller inputs
class Slow extends Error {}

const same = (a, b) => (typeof a === "object" && typeof b === "object" ? a.length === b.length && a.every((bit, i) => bit === b[i]) : a === b);
const extent = (cells) => (typeof cells === "object" ? cells.length : cells);

// `facts` is the problem's entry in site/problems.json, or what is needed of it: id,
// sizeCap, forbids and oneAnswer. `proved` is the text of a program that is proved right,
// and `patience` the milliseconds it may take in all. `input` is what the visitor
// wrote, or null for every input, or `draws` random ones where there is no end to them.
// `report` is told { steps, done } now and then, and { checking } once the program's
// own runs are over. The result is one of
//   { refused }                                       why the program cannot run
//   { bytes, say, right, should, steps, memory }      the run on one input. `right` is null if
//                                                     that cannot be told: the proved program takes
//                                                     too long, or it answers `should`, which
//                                                     need not be the only right answer
//   { bytes, done, steps, exact, checked, small, other }  the runs on all those inputs, steps added
//                                                     up; exact if they are all there are. `checked`
//                                                     of the answers and those on `small` more, smaller
//                                                     inputs were compared, and `other` of them
//                                                     may be right although they differ
//   { input, say, should } or { input, fault }        the first of them that went wrong
//   { fault, steps }                                  the error that ended the one run
export function attempt({ facts, program, proved, input, draws, patience }, report, random = Math.random) {
  const entry = INPUTS[facts.id];
  let bytes, run, code;
  try {
    const p = read(program), main = translate(p);
    bytes = size(main, facts.sizeCap);
    if (bytes === Infinity) return { refused: `it is too long for this problem, which allows ${facts.sizeCap.toLocaleString("en-US")} bytes of machine code` };
    if (uses(main, facts.forbids)) return { refused: `this problem does not allow ${facts.forbids.join(" or ")}` };
    run = prepare(main, p.vars.length);
    code = javascript(main, p.vars.length);
  } catch (e) {
    if (e instanceof Refused) return { refused: e.message };
    throw e;
  }
  const model = read(proved), modelMain = translate(model), modelRun = prepare(modelMain, model.vars.length);
  const isModel = code === javascript(modelMain, model.vars.length); // what is proved holds for this very program

  let done = 0, total = 0, told = performance.now();
  const tick = (steps) => {
    const now = performance.now();
    if (now - told > 100) { told = now; report({ steps: total + steps, done }); }
    return steps + 1e7;
  };
  const once = (x) => {
    try {
      return run(entry.cells(x), tick);
    } catch (e) {
      if (e instanceof Fault) return { fault: e.message, steps: e.steps };
      if (e instanceof TooLarge) return { fault: e.message, steps: null };
      throw e;
    }
  };
  // The proved program's answer, or null if `enough` says so of its steps first.
  const known = (x, enough) => {
    try {
      return modelRun(entry.cells(x), (steps) => { if (enough(steps)) throw new Slow(); return steps + 1e6; }).answer;
    } catch (e) {
      if (e instanceof Slow || e instanceof TooLarge) return null;
      throw e;
    }
  };
  const until = (ms) => { const end = performance.now() + ms; return () => performance.now() > end; };
  // Whether an answer is right, null if the other one can be right too.
  const compare = (answer, right) => same(answer, right) || (facts.oneAnswer ? false : null);

  if (input !== null) {
    const x = entry.read(input), { answer, ...r } = once(x);
    if (r.fault) return { bytes, ...r };
    report({ checking: true });
    const model = isModel ? answer : known(x, until(patience)), right = model === null ? null : compare(answer, model);
    return { bytes, ...r, say: entry.say(x, answer), right, should: right || model === null ? null : entry.say(x, model) };
  }

  const every = entry.every?.(), runs = [];
  for (const count = every ? every.length : draws; done < count; done++) {
    const x = every ? every[done] : entry.draw(random), r = once(x);
    if (r.fault) return { input: entry.write(x), fault: r.fault };
    runs.push({ x, answer: r.answer, extent: extent(entry.cells(x)) });
    total += r.steps;
  }
  report({ checking: true });
  const result = { bytes, done, steps: total, exact: Boolean(every), checked: 0, small: 0, other: 0 };
  if (isModel) return { ...result, checked: done };
  const wrong = (x, answer, right) => {
    const verdict = compare(answer, right);
    if (verdict === null) result.other++;
    return verdict === false && { input: entry.write(x), say: entry.say(x, answer), should: entry.say(x, right) };
  };
  // From the smallest up, so that if the time runs out, it does on the large ones.
  runs.sort((a, b) => (a.extent < b.extent ? -1 : a.extent > b.extent ? 1 : 0));
  let enough = until(patience);
  for (const { x, answer } of runs) {
    const right = known(x, enough);
    if (right === null) break;
    const bad = wrong(x, answer, right);
    if (bad) return bad;
    result.checked++;
  }
  // Then as many smaller inputs instead, drawn in the same way.
  enough = until(patience);
  for (let share = 1 / 4; result.checked < done && result.small < draws && share > 1e-15 && !enough();) {
    const x = entry.draw(random, share), right = known(x, (steps) => steps > QUICK);
    if (right === null) { share /= 4; continue; }
    const { answer, fault } = once(x), bad = fault ? { input: entry.write(x), fault } : wrong(x, answer, right);
    if (bad) return bad;
    result.small++;
  }
  return result;
}
