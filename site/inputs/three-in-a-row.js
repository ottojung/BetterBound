import { few, switches, values } from "../js/kinds.js";

export default few([values(9)], 512, (i) => [switches(i, 9)]);
