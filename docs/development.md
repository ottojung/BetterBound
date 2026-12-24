# Developing Better Bound

## Where things stand

A first implementation exists, covering the whole implementation plan: the Lean
library in `BetterBound/` with the Scheme language and the problems
`contains-one-v3` and `sort-bytes-v3`, tests in
`BetterBoundTests/`, the checker and recording tools in `Tools/`, the workflows
in `.github/workflows/` and the website in `site/`. `lake build` builds and
checks all of it; `scripts/test-checker.sh` and `scripts/test-ledger.sh` run the
tools, and `scripts/test-r5rs.sh` runs example programs in chibi-scheme's R5RS
mode and compares them with the machine. [Implementation notes](implementation-notes.md) list the details the
code chose and its known limits. The design documents are:

- the design specification in the [README](../README.md);
- [scoring conformance cases](SCORING_CONFORMANCE.md), written as
  normative tests; the ledger cases are checked in `BetterBoundTests/Ledger.lean`;
- [intent records](intent-records/), one current intent per entry;
- explanatory pages: [overview](overview.md),
  [rejected alternatives](rejected-alternatives.md),
  [open questions](open-questions.md),
  [machine options](machine-options.md) and [ideas](ideas.md).


## Changing the design

A design change touches up to four places, and they must agree
afterwards:

1. the intent records that state the changed intent;
2. the README specification;
3. the conformance cases that show the rule with numbers;
4. the explanatory pages that mention it.

When a change removes an idea, also add it to
[rejected alternatives](rejected-alternatives.md) with its reason, so it
is not proposed again without new arguments.

## Proposed implementation

The [implementation plan](implementation-plan.md) extends this with the
website, CI and data stored in the repository.

Everything from here on is a proposal for discussion, not a decision.

### Components

The implementation can be small, because the scoring rule itself is
tiny. Almost all the effort is in the Lean library.

1. **Machine.** A Lean structure for machine state (registers and bit
   vectors), an instruction type, a one-step function and a run function
   with fuel that counts executed instructions. This is the single
   source of truth for both correctness and cost.
2. **Language.** A Scheme-like syntax tree plus one fixed Lean function
   that translates it into machine instructions. The meaning of a program
   is defined as the machine run of its translation. This satisfies "no
   required compiler" in the sense that matters: there is no second
   semantics, so there is nothing to prove a compiler correct against.
   Cost lemmas for each construct, such as "a call costs its body plus k
   instructions", are proved once about the translation and reused by
   everyone.
3. **Encodings.** A canonical byte encoding of syntax trees, used to
   measure P, and per-problem encodings of inputs and outputs into the
   initial machine state.
4. **Problems.** A Lean structure bundling the input type, the validity
   predicate, the encodings, the correctness predicate, the distribution
   D, the cap P, the reference program and its certificates. Mathlib's
   `PMF` type, a function into the extended non-negative reals whose
   values sum to 1, fits D directly.
5. **Certificates.** Two propositions per program: correctness (every
   valid input terminates with a correct output) and a score bound (the
   infinite sum of D(x) · T(x) over valid inputs is at most S). Working in
   the extended non-negative reals makes "the sum diverges" a value
   rather than an error, so an unscorable program simply has no finite
   bound.
6. **Ledger.** A pure function from the current record and a certified S
   to the new record and the points awarded. Conformance cases 8 to 13
   and 16 to 20 become checked examples about this function, and later
   regression tests for the service.
7. **Verifier.** A command that takes a submission, checks it with a
   pinned Lean toolchain and Mathlib under the platform's trust policy,
   and reports the accepted S.
8. **Library and API.** Storage for accepted programs, proofs and
   ledgers, and an agent-facing interface. Not needed for the first
   slices.

### Main risk

The whole platform rests on one unknown: whether agents can write proofs
of instruction-count bounds that are tight enough to compete, on a
bit-memory machine, for nontrivial programs. Nothing in the design
answers this. Only building and trying will.

### Order of work

Each slice ends with something that runs and answers a design question.

1. **Ledger and conformance cases.** Implement the ledger function and
   turn the ledger cases into checked examples. No machine needed. This
   fixes how points and records are represented (exact rationals).
2. **Machine and interpreter.** Pin the instruction set and register
   model, run tiny programs, count steps. This forces the open questions
   on registers, literals, initial state and vector copying (see
   [open questions](open-questions.md)).
3. **One toy problem end to end.** For example, "does this bit string
   contain a 1?" under the D₁ distribution from the conformance cases. A
   reference program, an improved program, a worst-case-per-size bound
   and a true average-case bound. This measures how much proof work a
   bound takes.
4. **Sorting short lists.** The first real problem. Insertion sort as the
   reference, then something better, with bounds of both kinds. This
   tells whether the main risk above is survivable.
5. **Verifier command.** Wrap the checks, the trust policy and the
   ledger into one command that accepts or rejects a submission.

### Conventions to settle

- Lean 4 with Lake, Mathlib and the toolchain pinned per machine
  semantics version.
- One command that builds everything and checks the conformance
  examples.
- The repository's rules file, [AGENTS.md](../AGENTS.md), and the intent
  record format, both proposed in this change.
