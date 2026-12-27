import { number, few } from "../js/kinds.js";

export default few([number(1, 400)], 400, (i) => [i + 1]);
