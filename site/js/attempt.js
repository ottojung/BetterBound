// One press of a Run button: the program is read, checked against the problem's
// limits and run, on one input or on many: all of them, where a problem has few,
// and otherwise some drawn at random. Used by worker.js and scripts/try-program.mjs.
import { read, translate, size, uses, Refused } from "./scheme.js";
import { prepare, Fault, TooLarge } from "./machine.js";
import { INPUTS } from "./inputs.js";

// `input` is what the visitor wrote, or null for every input, or `draws`
// random ones where there is no end to them. `report`
// is told { steps, done } now and then. The result is one of
//   { refused }                                  why the program cannot run
//   { bytes, say, right, should, steps, memory } the run on one input
//   { bytes, done, steps, exact }                the runs on all those inputs, steps added up; exact if they are all there are
//   { input, say, should } or { input, fault }   the first of them that went wrong
//   { fault, steps }                             the error that ended the one run
export function attempt({ problem, sizeCap, program, input, draws }, report, random = Math.random) {
  const entry = INPUTS[problem];
  let bytes, run;
  try {
    const p = read(program), main = translate(p);
    bytes = size(main, sizeCap);
    if (bytes === Infinity) return { refused: `it is too long for this problem, which allows ${sizeCap.toLocaleString("en-US")} bytes of machine code` };
    if (uses(main, entry.forbids)) return { refused: `this problem does not allow ${entry.forbids.join(" or ")}` };
    run = prepare(main, p.vars.length);
  } catch (e) {
    if (e instanceof Refused) return { refused: e.message };
    throw e;
  }

  let done = 0, total = 0, told = performance.now();
  const tick = (steps) => {
    const now = performance.now();
    if (now - told > 100) { told = now; report({ steps: total + steps, done }); }
    return steps + 1e7;
  };
  const once = (x) => {
    try {
      const r = run(entry.cells(x), tick), right = entry.right(x, r.answer);
      const should = right === false ? entry.answer(x) : null;
      return { ...r, right, say: entry.say(x, r.answer), should: should === null ? null : entry.say(x, should) };
    } catch (e) {
      if (e instanceof Fault) return { fault: e.message, steps: e.steps };
      if (e instanceof TooLarge) return { fault: e.message, steps: null };
      throw e;
    }
  };

  if (input !== null) {
    const { answer, ...r } = once(entry.read(input));
    return { bytes, ...r };
  }
  const every = entry.every?.(), count = every ? every.length : draws;
  for (; done < count; done++) {
    const x = every ? every[done] : entry.draw(random), r = once(x);
    if (r.fault || r.right === false) return { input: entry.write(x), fault: r.fault, say: r.say, should: r.should };
    total += r.steps;
  }
  return { bytes, done, steps: total, exact: Boolean(every) };
}
