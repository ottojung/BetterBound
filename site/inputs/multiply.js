import { number, times, geometric, binary, problem } from "../js/kinds.js";

export default problem([number(0), number(0)], (random, share = 1) => { const width = geometric(random, 100 * share); return times(2, () => binary(random, width)); });
