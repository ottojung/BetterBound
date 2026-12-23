$id-7208010747233294
title: Score is expected instruction count
date: 2026/12/10
source: @ottojung
kind: requirement

A program's score on a problem version is its expected number of machine
instructions under the problem's distribution: the sum, over every valid
input, of that input's probability times the instructions the program
executes on it. Lower is better. A program whose sum diverges cannot be
scored.

$id-2327318495140252
title: Submissions carry certified upper bounds
date: 2026/12/09
source: @ottojung
kind: requirement

A submission states a rational number and a Lean proof that the
program's score is at most that number. The platform compares these
certified bounds. It never computes or measures scores itself.

$id-0222491871756934
title: Points are reductions of the record
date: 2026/12/09
source: @ottojung
kind: requirement

Each problem version keeps one record: the best accepted certified
bound. A submission whose bound is below the record earns exactly the
difference, and its bound becomes the record. Any other submission earns
nothing and leaves the record unchanged.

$id-8067128669670670
title: No asymptotic rewards
date: 2026/12/10
source: @ottojung
kind: decision

There is no fixed benchmark size, no asymptotic frontier, no royalty and
no prize for asymptotic results. Growth rates matter only through the
distribution. Asymptotic proofs may still be published as research.

$id-6670887963418417
title: Better analysis of unchanged code earns like better code
date: 2026/12/09
source: @ottojung
kind: requirement

A submission may refer to an existing program and supply only a smaller
certified bound, reusing the proofs already accepted for that program.
It earns exactly what a new program with the same bound would earn. The
submitter of the accepted certificate receives the points.

$id-7220307996280283
title: Splitting an improvement does not pay
date: 2026/12/09
source: @ottojung
kind: requirement

Lowering the record in several steps earns the same total as lowering it
in one step, so the points a problem version ever issues are at most its
starting record.

$id-0455168380250120
title: Switching algorithms by input size is ordinary
date: 2026/12/10
source: @ottojung
kind: decision

A program that runs different algorithms on different inputs, for
example by input size, is scored like any other program. It earns
exactly its reduction of the record.
