$id-2522536542194578
title: A problem fixes its task formally
date: 2026/12/09
source: @ottojung
kind: requirement

Each problem fixes the set of valid inputs, the values that a program is
called with for each of them, and a formal predicate that says which
answers are right.

$id-5132834167556280
title: Yes-or-no problems return `#t` and `#f`
date: 2026/12/26
source: @ottojung
kind: requirement

A program for a problem that asks a yes-or-no question returns `#t` for
yes and `#f` for no.

$id-5930739991942178
title: One way to type inputs for all problems
date: 2026/12/26
source: @ottojung
kind: requirement

"the same input parser for all the programs". What a visitor types is a row of expressions of the
language with spaces between them, such as `7 (vector 1 2 3)`, one for
each input of the program. Expressions like `(+ 1 2)` are worked out
before the program is called: "evaluate them before passing to the
function". That costs no steps.

$id-4490828758730786
title: Each problem chooses its own input distribution
date: 2026/12/10
source: @ottojung
kind: requirement

Each problem defines a probability distribution over all of its
valid inputs, with no size cutoff. Any probability distribution that can
be defined in Lean is allowed. Shapes such as a horizon, or "earthly"
and "galactic" choices, are suggestions for problem designers and never
rules.

$id-3836528428444117
title: No range of inputs is small only so that all can be tried
date: 2026/12/27
source: @ottojung
kind: requirement

"I don't like artificially restricting the domain just so that it could be checked
by the computer." No problem leaves inputs out so that a computer can go through
all the others: a leap year can be any year, and not only one of 400. A task that is
small by nature, such as a board of 3 by 3 squares, is fine: "some problems might
have that kind of shape, and that would be fine."

$id-5198616055601012
title: The starting record
date: 2026/12/24
source: @ottojung
kind: requirement

A problem's starting record B₀ is never a number that somebody writes down. It
is the proved score of a program: "the reference program must automatically
define the steps". That program comes in as a submission, like every other
($id-3067763793432602), so the first accepted one sets B₀. A problem that no program can be
proved to solve is not a problem here: "collatz is actually a bad example since
it cannot be proved." Correctness on every valid input stays required of every
submission.

$id-4363487998501232
title: The first submission earns no points
date: 2026/12/27
source: @ottojung
kind: decision

Proposed by Claude with $id-3067763793432602. The submission that sets a
problem's starting record earns nothing, because points are what is taken off
a record. A new problem has no record until then.

$id-2581742747057230
title: Requirements on how a program runs
date: 2026/12/24
source: @ottojung
kind: requirement

A problem may require more of a program than a correct answer on every valid
input: "we should be able to not only require that the program is correct on
all inputs, but also that the program ... behaves certain ways. And one of
those ways is that it uses at most this much space." A certificate proves the
requirement along with correctness. It is a yes or no requirement of its
problem; the score is still the expected number of steps.

$id-9023371453413223
title: A limit on space is a program that makes no vector
date: 2026/12/26
source: @ottojung
kind: decision

Proposed by Claude and accepted with the language. A problem that limits a
program's space does so by ruling out the operations that make a vector.
The program then has only the vectors of its input.

$id-9827676890149375
title: Programs have a maximum length
date: 2026/12/09
source: @ottojung
kind: requirement

Each problem sets a maximum length for programs. It counts everything in
the program, including constants and tables. Proofs do not count toward it.

$id-9006260934804596
title: The maximum is 1,000 words
date: 2026/12/26
source: @ottojung
kind: decision

Proposed by Claude and accepted with the language. A program has at most
1,000 words, on every problem. Every name, number and operation is a word,
and a written number counts one word for each of its binary digits.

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

Changing a problem's task, distribution, input values or prices, or
lowering its maximum program length, creates a new problem, and the old
board closes ($id-4433315622985627). A change that leaves every record true,
such as a higher maximum, a new operation or a lower price, keeps the board.
No change may silently reset or reprice an existing score history.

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
hold"). A problem's own rules, such as making no vector, are part of its
definition and are written in the same fields as every other problem's.

$id-2650667414654940
title: Every fact about a problem is written once
date: 2026/12/26
source: @ottojung
kind: requirement

Problem definitions are not "very customizable". What a problem's definition or a
submission already says, such as a limit or the starting record, is read from there
and never written again. Text that is the same for every problem, such as the instructions
for agents, comes from one place, so that a change to it reaches every problem at once.
