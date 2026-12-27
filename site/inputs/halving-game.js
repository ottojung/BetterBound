import { called, vector, flag, times, geometric, problem } from "../js/kinds.js";

// The largest power of 4 that is at most n.
const powerOf4 = (n) => (n < 4 ? 1 : 4 * powerOf4(Math.floor(n / 4)));

export default problem([called("a vector of #t and #f with 1, 4, 16, 64 or another power of 4 cells", vector(flag), (x) => x.length > 0 && powerOf4(x.length) === x.length)],
  (random, share = 1) => [times(powerOf4(geometric(random, 1000 * share) + 1), () => random() < 5 / 8)]);
