import { flag, vector, flips, geometric, problem, values } from "../js/kinds.js";

export default problem([values(16), vector(flag)], (random, share = 1) => [flips(random, 16), flips(random, geometric(random, 1000 * share))]);
