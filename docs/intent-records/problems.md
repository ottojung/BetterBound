$id-2522536542194578
title: A problem fixes its task formally
date: 2026/12/09
source: @ottojung
kind: requirement

Each problem version fixes a formal correctness predicate, the set of
valid inputs, and the representations of inputs and outputs on the
machine.

$id-4490828758730786
title: Each problem chooses its own input distribution
date: 2026/12/10
source: @ottojung
kind: requirement

Each problem version defines a probability distribution over all of its
valid inputs, with no size cutoff. Any probability distribution that can
be defined in Lean is allowed. Shapes such as a horizon, or "earthly"
and "galactic" choices, are suggestions for problem designers and never
rules.

$id-5198616055601012
title: The reference program has a finite score
date: 2026/12/10
source: @ottojung
kind: requirement

Each problem version starts from a verified reference program with a
finite certified score bound. That bound is the starting record.

$id-9827676890149375
title: Program description cap
date: 2026/12/09
source: @ottojung
kind: requirement

Each problem version sets a maximum program description length in bytes.
It is measured on a canonical binary encoding of the whole closed
submitted program, including embedded constants, tables and non-platform
dependencies. Proofs do not count toward it.

$id-5847988804896042
title: Correctness on every valid input
date: 2026/12/09
source: @ottojung
kind: requirement

A submitted program must provably terminate with a correct answer on
every valid input, including inputs that have zero probability under the
problem's distribution.

$id-6026127333167647
title: Changes create new problem versions
date: 2026/12/09
source: @ottojung
kind: requirement

Changing a problem's distribution, description cap, input encoding or
cost semantics creates a new problem version. No change may silently
reset or reprice an existing score history.
