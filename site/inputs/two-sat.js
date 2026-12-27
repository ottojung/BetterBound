import { number, vector, called, below, times, geometric, problem } from "../js/kinds.js";

const unknowns = (conditions) => Math.ceil((2 * conditions) / 3);

export default problem([called("a vector of conditions, each a vector of 2 numbers other than 0", vector(vector(number(-Infinity), 2)), (x) => x.flat().every(Boolean))],
  (random, share = 1) => {
    const m = geometric(random, 100 * share);
    return [times(m, () => times(2, () => (random() < 0.5 ? 1 : -1) * (1 + below(random, unknowns(m)))))];
  },
  ([x]) => (x.flat().every((s) => Math.abs(Number(s)) <= unknowns(x.length)) ? ""
    : `With ${x.length} condition${x.length === 1 ? "" : "s"}, the unknowns are numbered from 1 to ${unknowns(x.length)}: two for every three conditions, rounded up.`));
