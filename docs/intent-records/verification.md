$id-3181722737821941
title: Distributions are Mathlib probability mass functions
date: 2026/12/23
source: @ottojung
kind: decision

A problem's distribution is a Mathlib `PMF` over the problem's input
type. A score is the infinite sum, in the extended non-negative reals, of
each valid input's probability times the instructions the program
executes on it. Certified score bounds are rational numbers.

$id-0541852072237535
title: Trust only Lean's kernel and its standard axioms
date: 2026/12/23
source: @ottojung
kind: decision

The verifier accepts a proof only if Lean's kernel checks it using no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Proofs that
use `sorry`, `native_decide` or any added axiom are rejected.

$id-9310476001403780
title: Pinned Lean and Mathlib versions
date: 2026/12/23
source: @ottojung
kind: decision

At any time, exact versions of Lean and Mathlib are pinned, and every new
submission is checked with them. Moving to newer ones leaves the existing
records in place ($id-5730659167135669), and each record names the versions that
checked it.

$id-3591573085631838
title: Proof-checking budget per problem
date: 2026/12/23
source: @ottojung
kind: decision

Each problem version sets a budget on how much computation the verifier
may spend checking one submission's proofs, measured deterministically.
A submission whose proofs exceed the budget is rejected. The budget
limits how much of a program's work can be moved into its proofs, where
it is not scored.

$id-3569953765213771
title: Two separate kernels must accept every submission
date: 2026/12/24
source: @ottojung
kind: decision

A submission is recorded only if two separately written proof checkers
both accept it: Lean's own kernel and con-ron, the Rust port of the
verified kernel con-leche, both from the pinned Lean toolchain. The
verdict names both. A bug in one kernel then cannot by itself put a
false result on a board.

$id-3951478481921472
title: Small problems take a program without a proof
date: 2026/12/25
source: @ottojung
kind: requirement

"Problems without proof writing: for small problems, the checker simply runs
every possible input." Proposed by Claude and accepted: "Build all three". Where a
problem has few enough inputs, a submission can be a program alone. The checker establishes that it is right on every input and
works out its exact average. The result is held to the same rules as any other:
both kernels, the three standard axioms and the problem's budget. A submission
with a proof of its own is accepted on these problems too.
