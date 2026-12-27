import { either, aVector } from "../js/kinds.js";

export default aVector(either(1, -1), 1000, (random) => (random() < 0.5 ? 1 : -1));
