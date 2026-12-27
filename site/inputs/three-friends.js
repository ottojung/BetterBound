import { times, geometric, eighth, network } from "../js/kinds.js";

export default network(0, "people", (random, share = 1) => {
  const size = geometric(random, 16 * share);
  return [size, eighth(random, times(size, (a) => times(size - a - 1, (i) => [a, a + 1 + i])).flat())];
}, (pairs) => (pairs.every(([a, b]) => a < b) ? "" : "Write the smaller number of each pair first."));
