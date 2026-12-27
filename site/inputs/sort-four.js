import { number, vector, times, few, digit } from "../js/kinds.js";

export default few([vector(number(0, 3), 4)], 256, (i) => [times(4, (k) => digit(i, 4, k))]);
