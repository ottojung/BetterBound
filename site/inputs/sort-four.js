import { number, vector, alike, problem } from "../js/kinds.js";

export default problem([vector(number(0), 4)], (random, share = 1) => [alike(random, 4, 10 * share)]);
