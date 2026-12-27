import { number, times, few, digit } from "../js/kinds.js";

export default few([number(0, 7), number(0, 7), number(0, 7)], 512, (i) => times(3, (k) => digit(i, 8, k)));
