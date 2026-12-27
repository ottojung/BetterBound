$id-3181722737821941
title: Distributions are Mathlib probability mass functions
date: 2026/12/23
source: @ottojung
kind: decision

A problem's distribution is a Mathlib `PMF` over the problem's input
type. A score is the infinite sum, in the extended non-negative reals, of
each valid input's probability times the steps the program takes on it.

$id-0541852072237535
title: Trust only Lean's kernel and its standard axioms
date: 2026/12/23
source: @ottojung
kind: decision

The verifier accepts a proof only if Lean's kernel checks it using no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Proofs that
use `sorry`, `native_decide` or any added axiom are rejected.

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

Each problem sets a budget on how much computation the verifier may spend
checking one submission's proofs, measured deterministically. A
submission whose proofs exceed the budget is rejected. The budget limits
how much of a program's work can be moved into its proofs, where it is
not scored.

$id-1732915427787927
title: Every submission carries its program
date: 2026/12/26
source: @ottojung
kind: requirement

"all submissions should carry a program". Every submission has the same
two files, the complete program and the proof about it, also when the
program is one that somebody submitted before.

$id-0885483520584305
title: Any positive fraction can be a bound
date: 2026/12/26
source: @ottojung
kind: requirement

"We must absolutely support arbitrary rational bounds for the proofs". A
certified bound is any positive rational number, with any denominator.

$id-4938454127233198
title: There is one way to submit
date: 2026/12/27
source: @ottojung
kind: requirement

"We should only have one way to submit ... algorithms, and they should carry
proofs." Every problem takes a program and a proof that its contributor
writes. No problem, tool or page offers another way, also not where a problem
has so few inputs that a computer could try them all: a second way is "an
unnecessary complication". A proof may still go through all cases.

$id-3067763793432602
title: The project has no proofs of its own
date: 2026/12/27
source: @ottojung
kind: requirement

"there should be no such thing as our proofs. all proofs come from
contributors." The repository says what the problems are and what a
certificate has to say, and holds no program for a problem and no proof about
one. Every proof on a board came in as a submission. It was checked once, in
its contributor's fork: "that's the contributor's cis job". Better Bound's own
CI "must not check every proof"; it tests the tools and the website. Lemmas
that the library offers are checked with every submission that uses them.
