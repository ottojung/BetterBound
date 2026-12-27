import { number, alike, problem } from "../js/kinds.js";

export default problem([number(0), number(0)], (random, share = 1) => alike(random, 2, 100 * share));
