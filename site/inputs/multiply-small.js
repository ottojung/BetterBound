import { number, few, digit } from "../js/kinds.js";

export default few([number(0, 15), number(0, 15)], 256, (i) => [i % 16, digit(i, 16, 1)]);
