import { number, vector, below, times, geometric, problem, related } from "../js/kinds.js";

export default problem([vector(number(0, 3)), vector(number(0, 3))], (random, share = 1) => {
  const sites = times(geometric(random, 100 * share), () => [below(random, 4), below(random, 16), below(random, 4)]);
  return [sites.map(([a]) => a), sites.flatMap(([a, change, b]) => (change === 0 ? [b] : change === 1 ? [] : change === 2 ? [a, b] : [a]))];
}, ([s, t]) => (related(s, t) ? "" : "In this problem the second strand is always a copy of the first with a few changes, and this one is too different."));
