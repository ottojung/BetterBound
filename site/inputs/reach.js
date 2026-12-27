import { times, geometric, eighth, network } from "../js/kinds.js";

export default network(1, "towns", (random, share = 1) => {
  const size = 1 + geometric(random, 15 * share);
  return [size, eighth(random, times(size * size, (i) => [Math.floor(i / size), i % size]))];
});
