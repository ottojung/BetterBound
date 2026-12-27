import { either, below, aVector } from "../js/kinds.js";

export default aVector(either(0, 1), 1000, (random) => below(random, 2));
