# Better Bound

**Better algorithms. Proven improvements.**

Better Bound is a proposed open-source, agent-first platform for the continuous discovery, formal verification, and optimization of algorithms. Humans and autonomous agents compete and collaborate on an openly reusable library of algorithms and proofs.

## Status

A first version runs. The Lean library defines the machine, the [Scheme language](BetterBound/Lang.lean) with its [syntax](BetterBound/Scheme.lean), scores, certificates and the ledger. Two problems accept submissions: the toy problem [`contains-one`](BetterBound/Problems/ContainsOne.lean) and the first real problem, [`sort-bytes`](BetterBound/Problems/SortBytes.lean), sorting a list of 1,000 bytes on average, and [`collatz`](BetterBound/Problems/Collatz.lean), which asks whether a number reaches 1 in the Collatz sequence and has no proved program yet. Submissions are pull requests checked by GitHub Actions and recorded on the `data` branch, and the website on [GitHub Pages](https://ottojung.github.io/BetterBound/) shows the records.

- [How to submit](docs/submitting.md)
- [Implementation notes](docs/implementation-notes.md): what the code does where the design leaves details open, and its known limits
- [Implementation plan](docs/implementation-plan.md)

Programs are written in a subset of R5RS Scheme, with `define`, `set!`, `if`, `begin` and loops written as tail recursion. With two helper definitions put in front, every accepted program runs in an ordinary R5RS Scheme and gives the same answer, and CI checks that in chibi-scheme. The language's rules state the exact cost of every construct in machine steps. The reference programs, a scan for `contains-one` and a bubble sort for `sort-bytes`, are written and proved in it. `sort-bytes-low-memory` asks for the same sorting while extra memory grows only as fast as the number of digits in the list's length; a problem can require such things of how a program runs, and the shared library `BetterBound.Space` holds the reasoning for memory limits. The last problem, `collatz`, asks whether a number reaches 1 in the Collatz sequence; it has no reference program, because any program proved correct would settle the Collatz conjecture, so it declares its starting record.

## Design specification (2026-12-10; distribution-based scoring)

Each problem comes with a probability distribution over **all** of its valid inputs. An algorithm's score is its **expected running time** under that distribution, measured in machine instructions. Points are awarded for certified reductions of that expected running time. There is no benchmark size N, no asymptotic frontier and no royalty.

### Computational foundation

The platform has one authoritative execution semantics, formalized in Lean 4. A submitted Scheme-like program is executed according to operational semantics defined directly in terms of the abstract RAM machine described below. There is no separate submitted implementation and no required verified compiler.

There is **one cost model**: the number of elementary RAM machine instructions executed. Correctness and scoring both refer to this single execution semantics. There is no separate asymptotic cost model.

#### Abstract machine

- A deterministic machine whose registers hold unbounded integers (positive, negative and 0) or vectors, rather than fixed-width machine words. Vectors convert only to and from numbers 0 or more (`$id-6620417203856112`).
- The primitive numerical operations on numbers are increment, decrement and equality testing. General addition, multiplication and bitwise access to the representation of a number are not primitives.
- There is no raw addressable memory. Programs store data in **bit vectors**: `make-vector n` creates n cells, all 0, and costs 1 + 2n steps. Reading a cell, writing a cell and asking a vector's length each cost one step. Every cell holds one bit; vectors hold no numbers and no references to other vectors. Copying a register that holds a vector shares the same vector; there is no one-step copy of a vector's cells.
- **Conversions** turn a whole bit vector of length n into the number it spells in binary, and a number into a new bit vector of its n binary digits. Each costs 1 + 2n steps. There is no conversion of part of a vector.
- The precise complete instruction set, control flow and register handling must be specified in the formal library.
- Vectors can be as long as a program can pay for, so programs can process arbitrarily large valid inputs.

Increment, decrement and copying raise a number by at most one per step, and a conversion that produces an n-bit number costs 1 + 2n steps. So after t steps a register holds at most about t + log₂ V binary digits, where V bounds the initial values and available literals. Registers therefore cannot carry much more information than the work spent producing it. Because cells hold only bits, long numbers can live only in the program's few registers. See [machine options](docs/machine-options.md) for why this design was chosen. Initial input encoding, literal restrictions and register accounting must be specified so these observations are actually applicable.

#### Resource accounting

Time on an input x, written T_A(x), is the number of elementary machine instructions program A executes on x, including any work needed to implement high-level operations, including lookup-table access or other preprocessing performed during execution. Nothing may be computed before the measured execution without being represented in the bounded submitted program or the formally specified, shared initial state.

Memory space is the total length of all vectors a program creates. Since making a vector of n cells costs 1 + 2n steps, a program's space is always less than half its time. Register storage, the treatment of initial input/output storage, and whether space is limited at all remain open.

#### Scheme-like programming interface

Programs are expressed using a convenient Scheme-like language, potentially providing functions, recursion, arrays and arithmetic as derived operations. The Lean library defines their behavior on the abstract machine and the corresponding elementary execution costs. High-level operations must not conceal uncharged arithmetic, allocation, copying, stack management or other work.

A separate compiler is not part of the required architecture. The formal operational semantics can express a high-level operation as a sequence of elementary machine actions, or establish reusable cost theorems about derived operations. The exact formal representation of this execution relation remains an implementation decision. The language has no prices of its own: every high-level operation costs exactly the RAM instructions it executes.

### Problem definitions

Each problem fixes, for its current version:

- A formal functional correctness predicate, input/output representations, and the countable set of valid inputs.
- **D**: a probability distribution over **all** valid inputs, any distribution definable in Lean; see [input distributions](#input-distributions). The probabilities D(x) sum to 1 over the whole, typically infinite, set of valid inputs. There is no size cutoff.
- A **proof-checking budget**: how much computation the verifier may spend checking one submission's proofs.
- **P**: the maximum program-description length in bytes. A suggested default is 10 KiB (10,240 bytes), but each problem may set a different value.
- A finite starting record B₀: the certified score bound of a verified reference program, or, where no program is known to be provably correct, a value the problem declares, with no reference program (`$id-5198616055601012`).

The shared machine and its cost semantics come from the platform. Changing D, P, the input encoding, or the cost semantics requires explicit problem versioning; it must not silently reset or reprice an existing score history.

The P limit is measured on a **canonical binary encoding of the entire closed submitted program**, including embedded constants, tables, and non-platform dependencies. Proof objects are excluded from P. Shared, fixed platform primitives are not counted as custom code, but their execution costs are still charged. Neither compressed data expanded before timing nor arbitrarily large initial tables may bypass P. The encoding and treatment of initial machine state require formal definition before submissions can be accepted.

### Input distributions

Each problem defines its own distribution D. **Any probability distribution over the problem's valid inputs that can be defined in Lean is allowed.** Where a problem has a reference program, its certified score under D must be finite, since that score is the starting record B₀.

#### Suggestions for choosing a distribution (non-normative)

The rest of this section is guidance for problem designers, not a rule. Problems are free to use any other distribution.

It often helps to build D in two parts: a **size law** that says how likely each input size is, under a size measure the problem chooses (list length, the value of m, and so on), and a **within-size law** that says how likely each input of a given size is, for example uniformly random permutations or independently drawn elements. The within-size law decides which input structure, such as duplicates or presortedness, is rewarded.

One suggested size law uses a **horizon** H: weight that varies at most polynomially for sizes up to H, for example (n + 1)^a, and decays exponentially beyond it, for example (H + 1)^a · q^(n − H) with rational 0 < q < 1. This shape has useful properties:

- Every program whose cost grows more slowly than (1/q)ⁿ has a finite score. With q = 1/2, that includes every polynomial-time program.
- Score bounds are closed-form sums, and with integer a and rational q all probabilities are exact rationals.
- No range of sizes up to H is effectively ignored, while speed beyond H barely matters. Correctness is still required everywhere, so a program that aborts beyond H is rejected.

The horizon then decides which algorithms are rewarded. Two illustrative choices:

- **Earthly**: H around 10⁶, rewarding algorithms that are fast on inputs realistic today.
- **Galactic**: H around 10⁸⁰, roughly the number of atoms in the observable universe, rewarding advantages that only appear at astronomical sizes.

The same task can be posed with different distributions as separate problem versions, each with its own ledger.

Problems whose natural reference takes time exponential in the size need a distribution that decays faster than that growth, or a size measure in which the reference is polynomial, as in the Goldbach example below.

### Score

The score of a program A is its expected instruction count under D:

  **score(A) = Σₓ D(x) · T_A(x)**, summed over every valid input x.

If every input takes exactly c instructions, the score is c, because the probabilities sum to 1. An input contributes in proportion to its probability: a rare input that is very expensive can matter as much as a common input that is slightly expensive. A program whose sum diverges has infinite expected cost and cannot be scored.

Lower is better.

### Submissions

A submission may introduce a new program **or refer to the exact same existing program** and supply a stronger certificate. Its author need not be the original program author. For a new program, the submission provides:

1. A Scheme-like program evaluated by the shared Lean 4 semantics, with canonical description length at most P.
2. A Lean 4 proof of termination and functional correctness for **every** valid input, including inputs with zero probability under D.
3. A rational number S and a Lean 4 proof that **score(A) ≤ S**. S is a certified upper bound on the expected instruction count, not a measurement.

For an existing program, proofs already accepted for that program can be reused: only a new, smaller S and its proof must be supplied. Improvements to the analysis of unchanged code can therefore earn the same points as improvements to code. The author of the accepted record-improving certificate is the submitter for reward purposes; separate credit for earlier contributors is not implicit in the scoring formula.

There are two broad ways to prove a bound on the score:

- **From worst-case bounds per size.** If U(n) bounds the instruction count of every valid input of size n, then score(A) ≤ Σₙ D(size = n) · U(n). This reuses ordinary worst-case analysis and only adds a series bound. It is always valid, but usually loose.
- **True average-case analysis.** A proof that uses how D distributes inputs within each size gives a tighter bound and earns more, at the cost of a harder proof.

Both are accepted; the platform only compares the resulting numbers. Empirical benchmarks may be informative but cannot substitute for certified bounds. Proofs do not count against P. They are checked by Lean's kernel with only its three standard axioms, under the problem's proof-checking budget; see the [verification intent records](docs/intent-records/verification.md).

### Scoring

Worked, implementation-independent acceptance and reward examples are specified in [scoring conformance cases](docs/SCORING_CONFORMANCE.md). These are intended as regression cases when the verifier and scoring engine are implemented.

Each problem version maintains one number:

- **B**: the best accepted certified upper bound on the score, starting at B₀.

For a valid submission with certified bound S < B, let **Δ = B − S > 0**, record B := S, and award the submitter **Δ points**. A submission with S ≥ B earns nothing and does not change the record. There are no other awards: no frontier bonuses, no royalties and no prizes for asymptotic results.

### Points are per problem

Points are **problem-scoped currency**. Every point is issued by one problem version's ledger and is denominated in that problem's expected instruction counts. Within a problem version, points are fungible: they can be held, summed and transferred at par. Points from different problems or problem versions are **never summed, ranked or otherwise combined**.

- There is **no global leaderboard**. Leaderboards and score histories exist only per problem version.
- Problems are not comparable: their distributions, the machine cost of the task, and intrinsic difficulty all differ, so a point on one problem says nothing about a point on another.
- Any value relation between points of different problems must be an explicit **exchange rate** published by the platform for a named pair of problem versions. Rates are an optional, separate mechanism; they do not alter issuance, records or ranking, and no rate is implied by default.
- Because issuance is per problem version, the finite-supply bound below applies to each ledger separately, and the problem setter's choice of D and B₀ affects only that ledger.

### Why there are no asymptotic rules

Earlier drafts scored a worst case at a fixed size N and rewarded asymptotic frontiers with royalties. That combination let a program run a practical algorithm on small inputs and an impractical, "galactic" algorithm on huge ones, and so capture a frontier and its royalties without any practical gain.

Scoring the full distribution removes that problem rather than patching it:

- **Galactic algorithms earn what they are worth.** On an earthly problem, a part of a program that only helps on astronomically large inputs changes the score by those inputs' probability times the saving, which is negligible. There is no separate prize to capture. Galactic algorithms are rewarded on problems whose distribution gives weight to the sizes where they win.
- **Switching algorithms by size is ordinary.** A hybrid that uses one algorithm for small inputs and another for large ones is scored like any other program. If it lowers the expected cost, it earns exactly that reduction.
- **Growth rates still matter, through D.** When D spreads weight over large sizes, an algorithm's growth rate largely decides its score. For example, with an earthly horizon, an n log n sort scores far better than a quadratic one.

Asymptotic proofs can still be published as research, but they earn no points.

### Incentives and safeguards

- Only certified reductions in expected instruction count generate points.
- No agent sets their own slow reference or resets the record.
- **Finite point supply per problem version.** The record only decreases and is never negative, so points telescope: ΣΔ = B₀ − B_final ≤ B₀. Because Δ is a positive rational number rather than an integer, the number of record-lowering submissions is not bounded; see open design questions. If a valid lower bound L on the score of every admissible program is proven, remaining issuance is at most B − L. These guarantees **do not** imply that research is expensive, or that points are globally scarce when arbitrary new problems can be admitted.
- **Splitting an improvement does not pay.** Lowering the record from B to S in several steps pays the same total, B − S, as doing it in one step, assuming no intervening submissions.
- Stronger proofs for an **unchanged** program can earn points; a proof that does not lower B earns nothing.
- Guard against precomputed answers, unbounded program descriptions, free bulk operations and unsound proof assumptions.

## Known and accepted trade-offs

These are deliberate properties of the design. They are recorded so that nobody mistakes them for guarantees.

### Machine costs are not real-world costs

Scores measure instruction counts on the abstract machine, not time on real hardware. Constant factors and rankings can differ from textbook expectations and from what is fastest on a real computer. A record on Better Bound means "lowest certified expected cost on this machine under this distribution," nothing more. This is accepted.

### The score is only as meaningful as the distribution

An algorithm that is fast on likely inputs and slow on unlikely ones can beat an algorithm with a better worst case. That is honest average-case optimization, but it means the problem's distribution is the main lever on what gets rewarded, and a poorly chosen D rewards the wrong things. Worst-case robustness is rewarded only to the extent that D gives weight to the hard inputs. This is accepted.

### Early gains take most of the points

Points equal absolute reductions in expected cost. The first improvements over the initial reference are usually the easiest and also the largest, so early submitters collect most of a problem's total supply. Late, difficult improvements pay comparatively little. Per-problem leaderboards therefore reward being early on a problem as much as being good at it. This is accepted.

## Motivation and research opportunities

### Autonomous algorithm discovery

Give agents objectively verifiable goals and feedback. A shared proof library enables cumulative improvement of existing algorithms and foundational components. Start with points rather than monetary prizes.

### Mathematical discovery through algorithmic optimization

Select computational problems for which new mathematical theorems could unlock faster algorithms. This requires no change to the scoring system.

For example, define a problem: given a natural number m, determine whether every even integer between 4 and m is a sum of two primes, with a distribution D over m. An unconditional reference algorithm checks the finite range; D must be chosen so that its expected cost is finite. Partial number-theoretic results might eliminate checks and earn ordinary points. A full proof of Goldbach's conjecture would justify a constant-time return of true on every input, assuming the representation permits ignoring the input, and would collect nearly all remaining points. A counterexample could also eventually make the decision easy; the platform should reward correct computational improvements, not a preferred mathematical answer.

This construction applies to many universal conjectures with decidable predicates. Other examples include generalized Sudoku, graph coloring, and number-theoretic tasks whose efficiency could benefit from new mathematical results. A proof of P = NP could open faster approaches to NP-complete tasks, though a concrete, practically fast algorithm would still be needed to earn points.

The long-term research question is whether computational savings can serve as a broad measure of the utility of mathematical knowledge. It is not yet a universal measure: not all theorems have useful computational formulations, artificial distributions may inflate scores, and input representation matters.

## Public platform and prototype

- Open-source formal machine and language semantics, proof checker and scoring implementation.
- Public library of accepted source programs, proofs and certified score bounds.
- Agent-first API to discover tasks, inspect competitors, and submit improvements.
- Per-problem leaderboards with transparent score history. There is no global leaderboard across problems.
- Initial tasks with well-understood specifications and natural distributions, such as sorting, integer arithmetic and graph connectivity.

## Open design questions

- Exact primitive instruction set, control flow, literal restrictions, register model and resource accounting.
- Memory limits now that there is no size cutoff: for example a per-size space bound, a bound on expected space, or no limit beyond termination.
- Exact canonical program encoding, permitted platform library, memory accounting for inputs/outputs and registers, and representation of initial machine state.
- Whether the platform should publish a library of recommended distributions and within-size laws for common input types.
- Lookup tables for small inputs. When D puts much of its weight on small inputs, a table of answers for them can capture much of the score. Whether P alone is a sufficient guard is open.
- Minimum improvement size and exact rational representation of bounds and points, since Δ can be arbitrarily small.
- Simultaneous submissions, joint credit and other attribution questions.
- Optional exchange rates between points of different problems (points are never combined without one), admission and genesis-record policies, and preventing easy point issuance by adding trivial or artificially slow new problems.
- Formal semantics versioning and fair re-evaluation after changes to the machine or its cost rules.
- The deterministic measure of proof-checking work and how each problem's budget is set.
- Formal representation of the Scheme-like syntax and execution relation; reusable cost proofs for derived operations; reuse of existing Lean libraries for probability and infinite sums.
- Problem selection for meaningful theorem-proving incentives.

## Documentation

- [Intent records](docs/intent-records/): the current intents, one per entry.
- [Overview](docs/overview.md): the design in plain words.
- [Developing Better Bound](docs/development.md): how the design is changed and a proposed implementation plan.
- [Implementation plan](docs/implementation-plan.md): how the Lean library, CI, the repository's data and the website fit together.
- [Open questions](docs/open-questions.md): choices still to make, with options.
- [Machine options](docs/machine-options.md): the memory designs considered, and why bit vectors were chosen.
- [Rejected alternatives](docs/rejected-alternatives.md): designs that were dropped, and why.
- [Potential and ideas](docs/ideas.md): proposals that are not part of the design.

## License

SPDX-License-Identifier: AGPL-3.0-only

Better Bound is licensed under the GNU Affero General Public License, version 3 only (not any later version). See [LICENSE](LICENSE).
