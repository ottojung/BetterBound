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

Each version of the machine semantics pins the exact Lean and Mathlib
versions that every submission against it is checked with.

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
