import { few, switches, values } from "../js/kinds.js";

export default few([values(8)], 256, (i) => [switches(i, 8)]);
