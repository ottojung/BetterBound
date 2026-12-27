import { few, switches, values } from "../js/kinds.js";

export default few([values(7)], 128, (i) => [switches(i, 7)]);
