# Implementation notes

This page records what the first implementation does where the design leaves a
detail open, and the known limits of the submission pipeline. Everything here
is Claude's choice while building, not a decision by @ottojung, unless an intent
record says otherwise. Each item can be changed; a change to the machine creates
new problem versions.

## Where the code is

| Path | What it is |
|---|---|
| `BetterBound/Machine.lean` | The machine: values, instructions, one step, runs. Core Lean only. |
| `BetterBound/Runs.lean` | Basic facts about runs. Core Lean only. |
| `BetterBound/Lang.lean` | The Scheme-like language: statements, their translation to machine code, the `Big` rules that state each construct's cost, and the proof that the machine code follows them. Core Lean only. |
| `BetterBound/Encoding.lean` | The canonical byte encoding used for the size cap P. |
| `BetterBound/Semantics.lean` | Time, problems, scores and `Certified`, the statement every submission proves. |
| `BetterBound/Distributions.lean` | D₁ on bit strings and lemmas from time bounds to score bounds. |
| `BetterBound/Ledger.lean` | The record and points rule. Core Lean only. |
| `BetterBound/Registry.lean` | Facts about each problem that the tools need. Core Lean only. |
| `BetterBound/Problems/` | One file per problem version, with its reference program and certificate. `SortBytes/` holds the sorting problem's list lemmas and its reference program, proved without Mathlib; only the score lemma needs Mathlib. |
| `BetterBoundTests/` | Conformance cases and machine examples, checked by `lake build`. |
| `Tools/Check.lean` | `bb-check`, the trusted checker that job B runs. |
| `Tools/LedgerMain.lean` | `bb-ledger`, the trusted recording tool that job C runs. |
| `test-submissions/` | Submissions the checker must accept or reject, run in CI. |
| `.github/workflows/` | `ci.yml` (tests), `submission-build.yml` (job A, on the pull request), `submission.yml` (jobs B and C, from main), `pages.yml` (website). |
| `site/`, `scripts/site/` | The static website, its builder and its checks. `site/problems.json` is written by `bb-ledger problems`; `site/words.json` holds the plain-words description, example and input odds of each problem, written by hand. A problem without an entry there shows its registry summary. |

## Machine details chosen while building

- **Registers** are named by natural numbers. A program can use any register it
  names; since every register name is written in the program, the size cap P
  bounds how many registers a program can use. All registers start as the number
  0 unless the problem's input encoding sets them.
- **Literals.** `const r n` sets a register to a number written in the program.
  The encoding writes `n` in LEB128, so a literal costs bytes in proportion to its
  binary length, and large tables cannot hide in one literal.
- **Equality** `jeq a b t` compares two numbers. Comparing a vector is a fault.
- **`dec` on 0** leaves 0.
- **Binary order.** In both conversions, cell 0 holds the least significant
  binary digit. A number converts to its digits with no leading zeros, so 0
  becomes an empty vector.
- **Faults.** Using a value of the wrong kind, reading or writing past the end of
  a vector, or running past the last instruction stops the run with a fault. A
  faulted run is never correct, so a program must halt with `halt`.
- **`halt` costs one step**, like every other instruction except making a vector
  and the conversions.
- **The encoding** is one opcode byte per instruction followed by its operands in
  LEB128.

## The language

The language is a translation, not a second semantics: `Stmt.compile` turns a
statement into machine instructions and the program that runs is that list.
`Big c s t` is a big-step relation whose rules state each construct's cost
exactly, and `Big.sound` proves that the machine code does what the rules say.
The intent record says no verified compiler is required; this one is only a
convenience for proofs, and nothing trusts it, because the checker checks
statements about the machine code itself.

Choices made here: statements are plain instructions, sequences, `if` and
`while` on equality or inequality of two registers, and `repeat`, which writes a
statement out several times. There are no procedures or a stack yet.
`(if (= a b) t e)` costs 1 step beyond its branch when equal and 2 when not;
`(while (≠ a b) body)` costs 2 per round and 1 to leave. The table in
`BetterBound/Lang.lean` lists all of them.

## Problem versions

A problem id names one version: changing a distribution, a size cap, an
encoding or the machine means a new id, such as `sort-bytes-v2`, with its own
ledger. The data branch therefore keeps `problems/<id>/ledger.json` rather than
the plan's `problems/<problem>/<version>/`.

## The sorting problem

`sort-bytes` takes a list of bytes, each 8 bits stored least significant first,
one after another in the input vector, and asks for the same bytes in order of
value. A list of n bytes has probability 1/(2^(n+1) 256^n). The reference
program is an insertion sort that compares two bytes from the top bit down and
swaps them bit by bit. Its proof gives at most 174 n² + 121 n + 5 steps, and the
mean of n² under the distribution is 3, so B₀ = 3·174 + 121 + 5 = 648. A sharper
count of the same program gives 564; that proof is the test submission
`test-submissions/sort-bytes/tighter`.

## The proof-checking budget

The budget is counted in kernel heartbeats, Lean's deterministic count of the
kernel's memory allocations, in units of one thousand, as Lean's own
`maxHeartbeats` option is. `bb-check` gives every declaration to the kernel with
the heartbeats left in the budget, so checking stops once the budget is spent.
`contains-one` sets 100,000 (thousand); the faster test submission needs about 170.
`sort-bytes` sets 2,000,000, because a sorting proof is much longer; the sharper
test proof for it needs about 3,100. Heartbeat counts can change between
Lean versions, which is one more reason each semantics version pins its
toolchain.

## Why the checks use two workflows

Since December 2, 2026, GitHub blocks the `pull_request_target` trigger on
public repositories unless the owner re-allows it, so the plan's suggestion of
running all three jobs under it no longer works by default. Job A runs instead
in `submission-build.yml` on the pull request itself. For a pull request from
a fork that is the fork's copy of the file, with a read-only token and no
secrets, which is fine because nothing about job A is trusted. When it finishes,
`submission.yml` starts through `workflow_run`, which always runs main's copy.
It finds the pull request through GitHub's API by the built commit, inspects its
files, checks the compiled file (job B) and records the result (job C).

## How a submission is checked

Job A compiles the submission and writes its declarations in a plain-text form
with `bb-export` (the format is described in `Tools/Export.lean`). Job B never
loads a compiled file from the submission. `bb-check PROBLEM SUBMISSION.json`:

1. reads the text form with an ordinary JSON reader and rebuilds every name,
   universe level, term and declaration from it. The tables only refer back to
   earlier entries, and the reader refuses forward or out-of-range references,
   unknown entries, huge numbers, files over 512 MB, nesting deeper than the
   format uses, and anything that is not UTF-8 JSON, so a broken or hostile file
   can only be rejected;
2. loads only the trusted modules it names as imports, from job B's own build,
   with no environment extensions, so nothing in the submission runs. A module
   that is not in the trusted build stops the check;
3. requires a theorem `BetterBoundSubmission.certificate` whose statement is
   exactly `BetterBound.Certified P program NUM DEN` with NUM and DEN written as
   numbers, and checks that `Certified` and `P` come from the trusted library,
   not from the submission;
4. sends every declaration to Lean's kernel under the budget, using a copy of
   Lean's own replay code. A declaration the kernel does not accept, or that
   reuses a name the trusted library already has, rejects the submission;
5. collects every axiom the certificate depends on and accepts only `propext`,
   `Classical.choice` and `Quot.sound`. `sorry` and `native_decide` show up as
   the axioms `sorryAx` and `Lean.ofReduceBool` and are rejected.

Job B also records the SHA-256 of the text form it checked in the verdict, and
job A keeps the file itself as a workflow artifact for 90 days.
`scripts/test-hostile.py` runs in CI and feeds the checker 18 broken or hostile
text forms, from cut-off JSON to a proof swapped for its own statement, and checks
that each is rejected for the expected reason.

## Known limits

- **The checked text form is only as faithful as the compiler.** Job B judges
  exactly the declarations in the text form, and the kernel checks each one, so a
  crafted file can no longer mislead the checker's loader: its worst outcome is
  a rejection, or a crash that leaves no verdict. What a text form cannot show is
  whether it came from the recorded source. A submission whose code made the
  compiler or `bb-export` in job A write something else would be judged on what
  it wrote. That can only make the recorded source wrong, never make an unproved
  claim pass: whatever the text says is checked by the kernel against the trusted
  library. The verdict's SHA-256 makes the mismatch detectable:
  `scripts/reproduce.sh` compiles a recorded source again and compares.
- **Deeply nested terms.** The kernel checks terms recursively, so a term nested
  millions of levels deep could exhaust the checker's stack and crash it. A crash
  gives no verdict, so the bot reports that the checker could not finish.
- **Spam.** Anyone can open pull requests. GitHub asks the repository owner to
  approve the first workflow runs of a first-time contributor, which slows
  floods; there is no other rate limit yet.
- **One file per submission.** A submission is one Lean file. Larger proofs need
  to fit in it.
- **Mathlib version.** The pinned Mathlib is v4.34.0 with Lean v4.34.0, because
  its prebuilt files were already on marceline-dev. Moving to a newer version is a
  semantics version change.
