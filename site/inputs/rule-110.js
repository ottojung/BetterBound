import { called, vector, flag, flips, geometric, problem } from "../js/kinds.js";

export default problem([called("a vector of #t and #f with an odd number of cells", vector(flag), (x) => x.length % 2 === 1)],
  (random, share = 1) => [flips(random, 2 * geometric(random, 1000 * share) + 1)]);
