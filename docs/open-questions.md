# Open questions

These are design choices that belong to @ottojung. Each has the
question, why it matters, the options, and a suggested pick. The picks
are proposals by Claude, not decisions.

The first three change what the design is, and all three are now
decided. The rest are policies that
can be settled as the prototype reaches them. Questions already listed
in the README say so.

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

### 4. Memory limits (listed in the README)

Under the vector design, making n cells costs 1 + 2n steps, so a
program's vectors never total more than half its instruction count.
Memory cannot outgrow time, so a separate limit adds nothing for abuse
prevention.

**Suggested pick:** no memory limit, and no space metric in the
specification until a problem needs one.

### 5. Who admits problems and sets B₀ (listed in the README)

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

### 6. Minimum improvement size (listed in the README)

Δ can be any positive rational, so improvements can be arbitrarily small.
Splitting never pays, so tiny submissions earn tiny amounts and cost the
verifier work.

**Options:** no minimum; a minimum relative to the record, such as one
millionth of B; a minimum in absolute instructions.

**Suggested pick:** no minimum, plus rate limits on the verifier queue.

### 7. Simultaneous submissions (listed in the README)

**Suggested pick:** submissions are accepted in one strict order, and
each is judged against the record at its own turn. Two submissions with
bounds 7 and 6 against a record of 8 earn 1 and 1 if 7 lands first, or
2 and 0 if 6 lands first.

### 8. The platform library (listed in the README)

Shared platform operations are free in P but charged at run time. A rich
library makes problems easier, and a library operation that solves a
problem outright would empty it.

**Suggested pick:** a small library, versioned with the semantics,
containing only general building blocks.

### 9. Semantics versions and ledgers (listed in the README)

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

### 11. Exchange rates (listed in the README)

**Suggested pick:** leave them out of the prototype. Decide later whether
the platform publishes rates or something like a market sets them.

### 12. Lookup tables for small inputs (listed in the README)

**Suggested pick:** rely on P and revisit with real problems. Tables only
matter when D puts much of its weight on small inputs, and that is a
choice each problem makes.

### 13. Repository conventions (new)

This change proposes an [AGENTS.md](../AGENTS.md) and intent records in
the style of Janise and Ivanka.

**Options:** keep the README as the long-form specification beside the
intent records; or shorten the README to an introduction and move the
specification to `docs/design.md`, as Janise does.

**Suggested pick:** keep the README specification for now, and treat the
intent records as authoritative where the two disagree.

### 14. The first problems (listed in the README)

**Suggested pick:** one toy decision problem under D₁ to prove the
pipeline, then sorting short lists. Leave graph problems until question
1 is settled, because they are the most sensitive to it.

### 15. Copying a register that holds a vector (new)

A register can hold a vector. If copying that register copied every
cell in one step, a program could duplicate a million bits for free.

**Options:** copying a register shares the same vector, so both
registers see the same cells; or copying a register copies the cells
and costs as much as making the vector.

**Suggested pick:** sharing. A program that wants a real copy makes a
new vector and copies the bits one by one, paying for each.

