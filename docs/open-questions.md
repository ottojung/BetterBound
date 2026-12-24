# Open questions

These are design choices that belong to @ottojung. Each has the
question, why it matters, the options, and a suggested pick. The picks
are proposals by Claude, not decisions.

The first three change what the design is, and all three are now
decided. The rest are policies that
can be settled as the prototype reaches them. Questions already listed
in the [specification](specification.md) say so.

## Questions that change the design

### 1. Is random access meant to cost the distance travelled? (decided)

Decided by @ottojung on Dec 23: there is no raw memory. Programs use bit
vectors, `make-vector n` costs 1 + 2n, reading and writing a cell costs
one step, and whole vectors convert to and from numbers at 1 + 2n. See
the [machine intent records](intent-records/machine.md) and the
comparison in [machine options](machine-options.md).

### 2. Can proofs do the program's work for free? (decided)

Decided by @ottojung on Dec 23: each problem version sets a
deterministic proof-checking budget. See the
[verification intent records](intent-records/verification.md).

### 3. Which representation and trust policy does the first verifier use? (decided)

Decided by @ottojung on Dec 23: distributions are Mathlib `PMF`s, scores
are sums in the extended non-negative reals, bounds are rationals, only
the kernel and its three standard axioms are trusted, and Lean and
Mathlib are pinned per semantics version. See the
[verification intent records](intent-records/verification.md).

## Policies to settle along the way

### 4. Memory limits (decided)

Decided by @ottojung on Dec 24: a problem can require how a program behaves, such
as how fast its extra memory may grow. Problems that ask for nothing have no
limit. See the [problem intent records](intent-records/problems.md) and
[implementation notes](implementation-notes.md#memory-limits).

### 5. Who admits problems and sets B₀ (listed in the specification)

Per-problem currencies already stop a problem with an inflated B₀ from
devaluing other problems. Inside one problem, a loose B₀ is a pool of
points that anyone can claim by proving the reference program's real
score, with no new code.

**Options:** open admission with any B₀; curated admission by the
maintainers; curated admission plus a rule that B₀ is as tight as the
setter can reasonably prove.

**Suggested pick:** curated admission during the prototype, with no
tightness rule. A loose B₀ is an honest analysis bounty, which the
design already rewards.

### 6. Minimum improvement size (listed in the specification)

Δ can be any positive rational, so improvements can be arbitrarily small.
Splitting never pays, so tiny submissions earn tiny amounts and cost the
verifier work.

**Options:** no minimum; a minimum relative to the record, such as one
millionth of B; a minimum in absolute instructions.

**Suggested pick:** no minimum, plus rate limits on the verifier queue.

### 7. Simultaneous submissions (listed in the specification)

**Suggested pick:** submissions are accepted in one strict order, and
each is judged against the record at its own turn. Two submissions with
bounds 7 and 6 against a record of 8 earn 1 and 1 if 7 lands first, or
2 and 0 if 6 lands first.

### 8. The platform library (listed in the specification)

Shared platform operations are free in P but charged at run time. A rich
library makes problems easier, and a library operation that solves a
problem outright would empty it.

**Suggested pick:** a small library, versioned with the semantics,
containing only general building blocks.

### 9. Semantics versions and ledgers (listed in the specification)

Every change to the machine creates new versions of every problem. Early
on, the machine will change often.

**Suggested pick:** open no real ledgers until the machine is frozen.
Prototype ledgers are throwaway. After that, a semantics change creates
new problem versions and keeps old records as they were, with no
migration.

### 10. Randomized programs (new)

The machine is deterministic. Average-case behaviour comes only from the
input distribution.

**Suggested pick:** deterministic programs only for now. The input
distribution already covers most uses of randomness, such as quicksort on
random inputs.

### 11. Exchange rates (listed in the specification)

**Suggested pick:** leave them out of the prototype. Decide later whether
the platform publishes rates or something like a market sets them.

### 12. Lookup tables for small inputs (listed in the specification)

**Suggested pick:** rely on P and revisit with real problems. Tables only
matter when D puts much of its weight on small inputs, and that is a
choice each problem makes.

### 13. Repository conventions (done)

The README is a short introduction, the long design is the
[specification](specification.md), and the intent records win where the two
disagree. [AGENTS.md](../AGENTS.md) has the rules. This was Claude's choice, made
while getting the repository ready for visitors.

### 14. The first problems (listed in the specification)

**Suggested pick:** one toy decision problem under D₁ to prove the
pipeline, then sorting lists. Leave graph problems until question
1 is settled, because they are the most sensitive to it.

### 15. Copying a register that holds a vector (decided)

Decided by @ottojung on Dec 23: copying a register that holds a vector
shares the vector. See the [machine intent records](intent-records/machine.md).

### 16. A pull request from a real fork (open)

Checks run in the contributor's own fork, on their account (see the
[implementation notes](implementation-notes.md#where-the-checks-run)). Every part
was tested on this repository, and signed results were checked live, but no pull
request from another account's fork has been seen yet, because no second account
was at hand. The first outside submission is that test. Things to watch then:
that GitHub's approval for a new account is given, that the fork's Submit run
finds the reusable `check.yml` and signs, and that `submission.yml` reads the
fork's attestation and records the result.
