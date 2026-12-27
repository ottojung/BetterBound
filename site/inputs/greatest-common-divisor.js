import { number, below, times, problem } from "../js/kinds.js";

export default problem([number(0, 65535), number(0, 65535)], (random) => times(2, () => below(random, 65536)));
