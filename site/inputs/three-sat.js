import { number, vector, called, below, times, geometric, problem } from "../js/kinds.js";

export default problem([called("a vector of conditions, each a vector of 3 numbers from 1 to 12 or from -1 to -12", vector(vector(number(-12, 12), 3)), (x) => x.flat().every(Boolean))],
  (random, share = 1) => [times(geometric(random, 51 * share), () => times(3, () => (random() < 0.5 ? 1 : -1) * (1 + below(random, 12))))]);
