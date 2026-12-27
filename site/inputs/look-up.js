import { number, vector, called, below, times, geometric, problem, ascending, inOrder } from "../js/kinds.js";

export default problem([number(0, 1023), called("a vector of such numbers in order, smallest first", vector(number(0, 1023)), ascending)],
  (random, share = 1) => [below(random, 1024), times(geometric(random, 1000 * share), () => below(random, 1024)).sort(inOrder)]);
