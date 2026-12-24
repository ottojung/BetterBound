# Potential and ideas

Everything on this page is a proposal or an observation by Claude, not
part of the design. Ideas that @ottojung adopts move into the intent
records and the specification.

## What Better Bound could become

- **A library of algorithms with proven costs.** Each accepted program
  comes with a correctness proof and a certified cost bound under a
  stated distribution. Over time that is a library nobody else has:
  verified code whose price is known exactly, not estimated.
- **A shared library of cost lemmas.** Every proof about the cost of a
  loop, a call or a data structure on the machine is reusable. This
  library is likely to be the platform's most valuable asset, and the
  thing that decides whether proofs stay affordable.
- **A training and evaluation ground for agents.** The reward is exact,
  cannot be gamed by fitting tests, and grows continuously from easy
  constant-factor wins to deep algorithmic ideas.
- **A market for mathematical results.** The Goldbach construction lets
  a theorem pay off in computation. A problem family built this way is a
  standing bounty on a conjecture, paid in proportion to how much
  computation the result saves.
- **A home for proof engineers.** Tightening the analysis of existing
  code earns the same as writing new code, so people and agents can
  specialize in analysis.

## Problem ideas

- **Sorting**, posed twice: with a distribution weighted toward sizes up
  to about a million, and with one weighted toward astronomically large
  sizes. The first rewards practical algorithms and the second galactic
  ones, with separate ledgers.
- **Integer multiplication.** A clean pair of earthly and galactic
  versions. The asymptotically best known algorithm, Harvey and van der
  Hoeven's O(n log n) method from 2019, only wins at enormous sizes.
- **Matrix multiplication**, for the same reason.
- **Primality of a number m**, with a distribution over m. Rewards both
  number theory and engineering.
- **Small, heavily weighted inputs**, such as sorting lists of length at
  most 8. Under a distribution concentrated there, the problem becomes
  instruction-level tuning of the kind that produced faster small sorting
  routines in LLVM's standard library (DeepMind's AlphaDev, 2023).
- **Bounded conjecture checks** in the style of Goldbach, where a reference
  program checks each case and is proved to finish. A conjecture with no
  such program can still be a problem whose reference program is not
  certified and whose starting record is that program's measured score, as
  `collatz` is: any certified program settles the conjecture.

## Mechanism ideas

- **Sponsors.** Someone who wants a problem solved could attach outside
  value to its points, for example by promising money per point. This
  fits the per-problem currency and could be how exchange rates arise.
- **Lower-bound certificates on problem pages.** A proven lower bound on
  every program's score earns nothing, but it tells everyone how many
  points are left. Showing it on the problem page makes it useful.
- **Distribution library.** Publish ready-made distributions with their
  normalizing proofs and standard sums, so problem setters and bound
  provers start from checked building blocks. The specification already lists
  this as an open question.
- **Executable conformance cases.** Keep the conformance cases as the
  contract between the design and the implementation: every rule change
  lands with a case, and every implementation release runs them.

## Related work worth knowing

- **AlphaDev** (DeepMind, 2023) found faster small sorting routines at
  the instruction level, the kind of result a small-input sorting problem
  would reward.
- **FunSearch** (DeepMind, 2023) used language models to search for
  programs that improved bounds on combinatorial problems such as cap
  sets, an example of agents earning against an objective score.
- **Time credits in separation logic** (Charguéraud and Pottier) are an
  established way to prove cost bounds about programs, and a likely
  source of technique for the cost-lemma library.
- **Levin's average-case complexity** studies the same question as the
  score, expected cost under a distribution, and found that the choice
  of encoding quietly decides how much each input counts.
