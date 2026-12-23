# Open questions

These are design choices that belong to @ottojung. Each has the
question, why it matters, the options, and a suggested pick. The picks
are proposals by Claude, not decisions.

The first three change what the design is. The rest are policies that
can be settled as the prototype reaches them. Questions already listed
in the README say so.

## Questions that change the design

### 1. Is random access meant to cost the distance travelled?

**Why it matters.** The README notes that with only increment, decrement
and copying, no register value exceeds V + t after t steps. Memory
addresses are register values, so reaching address a takes at least
a − V steps. Moving between far-apart parts of memory therefore costs the
distance between them, as on a tape. Sequential algorithms are fine:
merge sort's passes walk memory in order. Algorithms built on jumping
around pay up to the size of memory per jump: binary search, hashing,
heaps, union-find, and graph traversal over adjacency arrays.

The README accepts that machine costs differ from real hardware
([trade-offs](intent-records/trade-offs.md)). That acceptance was made
while asymptotic classes were still judged in a separate language cost
model. With one cost model, the machine alone now decides which
algorithm families win, and this is a difference in growth rate, not in
constant factors. Graph connectivity, one of the suggested first
problems, is where it would show first.

**Options.**

1. **Keep the machine as it is.** Random access costs distance, and that
   is part of what the platform measures.
2. **Add unit-cost doubling and halving.** Address a can be built in
   about log a steps. Registers can then hold about t bits after t
   steps, so the information they carry still grows only linearly with
   time, but the V + t value bound no longer holds. Equality on long
   values would then compare many bits in one step, and that needs its
   own check for free bulk work.
3. **Charge by operand length.** Allow doubling and halving, but every
   primitive costs the bit length of its operands. Free bulk work is ruled
   out by construction, and random access costs about log² a.

**Suggested pick: 3.** It keeps the intent behind the current register
rules, that registers must not do hidden work cheaply, by charging for
bits directly instead of limiting values, and it gives standard
random-access algorithms their usual growth up to log factors. If
tape-like costs are intended, option 1 is consistent, and the README
should then say plainly that random access costs distance.

### 2. Can proofs do the program's work for free?

**Why it matters.** Proofs do not count toward P, and checking them is
not part of the score. Take the README's Goldbach problem. A program can
be `if m ≤ X then true else check-from(X)`, which is a few bytes. Its
correctness proof must show the conjecture for every even number up to
X, and Lean can prove that by brute-force computation in the kernel. The
work moves from the measured run into proof checking, which nobody pays
for, and whoever spends the most checking time takes the points. This is
not new mathematics, only relocated computation. The cap P cannot stop
it, because the program stays tiny. It matters for any problem whose
answers on a large range compress well. It does not matter for sorting,
where every input needs its own answer.

**Options.**

1. **Accept it.** A checked fact is knowledge, and the checker's time is
   its price.
2. **Give each problem a deterministic proof-checking budget**, for
   example a cap on kernel work per submission. The verifier needs some
   budget anyway to protect itself, and the budget then decides how much
   precomputation-by-proof a problem allows.
3. **Count proof-checking work in the score.** Precise but complicated,
   and it ties scores to Lean's implementation details.

**Suggested pick: 2.** It turns an accident into a parameter, keeps the
verifier safe, and still lets real theorems, whose proofs are short, pay
off.

### 3. Which representation and trust policy does the first verifier use?

**Why it matters.** "Any distribution definable in Lean" and "proof
trust policy" are both open in the README. Together they decide what a
submission concretely is, and every certificate depends on them.

**Options.**

1. Distributions as Mathlib's `PMF` over the problem's input type,
   scores as infinite sums in the extended non-negative reals, bounds as
   rationals. Trust only Lean's kernel with its three standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`), and reject `sorry`,
   `native_decide` and any added axiom. Pin the Lean and Mathlib
   versions per semantics version.
2. A custom, more restricted distribution language, for example only
   finite mixtures of named shapes. Easier to check, but it contradicts
   the intent that any Lean-definable distribution is allowed.

**Suggested pick: 1.** It matches the intents and uses what Mathlib
already provides.

## Policies to settle along the way

### 4. Memory limits (listed in the README)

Under the current machine, a program cannot touch an address above
V + T, so its memory high-water mark is at most V + T + 1, where T is
its own instruction count. A separate limit adds nothing for abuse prevention. Under options
2 or 3 of question 1, memory can be sparse and far larger than time, but
memory is not scored, so only the reference interpreter needs to store it
sparsely.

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
