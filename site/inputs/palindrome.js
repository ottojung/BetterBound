import { flag, vector, called, flips, geometric, problem } from "../js/kinds.js";

export default problem([called("a vector of an even number of #t and #f", vector(flag), (x) => x.length % 2 === 0)], (random, share = 1) => {
  const half = flips(random, geometric(random, 500 * share));
  return [[...half, ...(random() < 0.5 ? flips(random, half.length) : [...half].reverse())]];
});
