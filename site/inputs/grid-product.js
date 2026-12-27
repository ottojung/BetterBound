import { times, flips, geometric, problem, grid } from "../js/kinds.js";

export default problem([grid, grid], (random, share = 1) => { const size = geometric(random, 16 * share); return times(2, () => times(size, () => flips(random, size))); },
  ([a, b]) => (a.length === b.length ? "" : "Both grids need the same size."));
