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
title: The starting record
date: 2026/12/24
source: @ottojung
kind: requirement

Every problem has a reference program whose score is proved, and its
starting record B₀ is that proved score: "the reference program must
automatically define the steps". A problem whose reference program cannot
be proved correct is not a problem here; the Collatz problem was removed for
that reason: "collatz is actually a bad example since it cannot be proved.
let's delete collatz problem from the website." Correctness on every valid
input stays required of every submission.

$id-2581742747057230
title: Requirements on how a program runs
date: 2026/12/24
source: @ottojung
kind: requirement

A problem may require more of a program than a correct answer on every valid
input: "we should be able to not only require that the program is correct on
all inputs, but also that the program ... behaves certain ways. And one of
those ways is that it uses at most this much space." A certificate proves the
requirement along with correctness. A limit may be stated as a rate of growth,
with one constant for every input; the first example is a sorting problem that
requires space usage "to be logarithmic". Limits on space are expected to be
common, so the reasoning about them is part of the shared library. Such a limit
is a yes or no requirement of its problem; the score is still the expected
number of steps.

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
title: Changes that could make a record untrue create a new problem
date: 2026/12/26
source: @ottojung
kind: requirement

Changing a problem's task, distribution, input encoding or cost semantics, or
lowering its description cap, creates a new problem, and the old board closes
($id-4433315622985627). A change that leaves every record true, such as a higher
cap, a new operation or a lower price, keeps the board. No change may
silently reset or reprice an existing score history.

$id-2122960737500393
title: Every problem is represented the same way
date: 2026/12/24
source: @ottojung
kind: requirement

"every single problem definition must be uniformly represented in the
data. we distinguish things only for the purposes of examples on the home
page." Every problem has the same fields with the same meaning, in the
registry, in the data the tools write and in the site's words, and no tool
or page asks which kind of problem it is. Every accepted result is recorded
the same way and at once; no problem holds results back ("remove the
hold"). A problem's own rules, such as a memory limit, are part of its
definition and are written in the same fields as every other problem's.
Every problem has a reference program: "each with a reference program."

$id-2650667414654940
title: Every fact about a problem is written once
date: 2026/12/26
source: @ottojung
kind: requirement

Problem definitions are not "very customizable". What a problem's definition or its
reference program already says, such as a limit or the starting record, is read from there
and never written again. Text that is the same for every problem, such as the instructions
for agents, comes from one place, so that a change to it reaches every problem at once.
