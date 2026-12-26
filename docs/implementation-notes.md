# Implementation notes

This page records what the first implementation does where the design leaves a
detail open, and the known limits of the submission pipeline. Everything here
is Claude's choice while building, not a decision by @ottojung, unless an intent
record says otherwise. Each item can be changed; a change to the machine that
could make records untrue closes every board and opens new ones.

## Where the code is

| Path | What it is |
|---|---|
| `BetterBound/Machine.lean` | The machine: values, instructions, one step, runs. Core Lean only. |
| `BetterBound/Runs.lean` | Basic facts about runs. Core Lean only. |
| `BetterBound/Lang.lean` | The structured language that programs translate to: operations, statements, their translation to machine code, the `Big` rules that state each construct's cost, and the proof that the machine code follows them. Core Lean only. |
| `BetterBound/Scheme.lean` | Programs in a subset of R5RS Scheme (`Scheme.Program`), their rules (`valid`), their translation to the structured language, the R5RS text they print as (`render`) and the R5RS definitions of the two conversions (`prelude`). Core Lean only. |
| `BetterBound/SchemeSyntax.lean` | `scheme! "..."`, which reads R5RS text into a `Scheme.Program` while the file is compiled and explains any rule it breaks. |
| `BetterBound/Encoding.lean` | The canonical byte encoding used for the size cap P. |
| `BetterBound/Semantics.lean` | Time, problems, scores and `Certified`, the statement every submission proves. |
| `BetterBound/Distributions.lean` | D₁ on bit strings and lemmas from time bounds to score bounds. |
| `BetterBound/Exec.lean`, `BetterBound/ExecTactic.lean` | Rules and the tactic `wp`, with which a proof follows a program form by form while Lean keeps the registers, vectors and steps. Core Lean only. |
| `BetterBound/Expectations.lean` | Means of polynomials in the input's size, for lists, whole numbers and other inputs with a size. |
| `BetterBound/EveryInput.lean`, `BetterBound/Listings.lean` | Running a program on every input of a problem in a way the kernel computes quickly, the proof that this says what the machine does, and the problems it is used for; see [Programs without a proof](#programs-without-a-proof). Core Lean only. |
| `BetterBound/Ledger.lean` | The record and points rule. Core Lean only. |
| `BetterBound/ProblemInfo.lean`, `BetterBound/Registry.lean` | Facts about each problem that the tools need. Core Lean only. `scripts/problem-facts.lean` writes the second. |
| `BetterBound/Problems.lean` | The list of problems, in the site's order. |
| `BetterBound/Problems/` | One file per problem version, with its reference program and its certificate. A problem's folder holds `Task.lean`, what the problem asks, and `Reference.lean`, the program and its proof of correctness and steps, both without Mathlib; the file beside the folder adds the distribution and the score. `Certify.lean` turns a bound on the steps into a certificate, and `Rows.lean` has the lemmas about numbers written one after another in a vector. `SortBytes/` holds the sorting problem's list lemmas and its reference program, proved without Mathlib; only the score lemma needs Mathlib. |
| `BetterBoundTests/` | Conformance cases and machine examples, checked by `lake build`. `R5RS.lean` holds the programs that `scripts/test-r5rs.sh` runs in an ordinary R5RS Scheme. |
| `scripts/problem-facts.lean` | Reads the facts about every problem off its Lean files and writes them where the tools and the site need them; see [Adding a problem](adding-a-problem.md). |
| `Tools/R5RSMain.lean` | `bb-r5rs`, which writes the programs of `BetterBoundTests/R5RS.lean` as R5RS files with the machine's answers. |
| `Tools/StepsMain.lean` | `bb-steps`, which runs given programs on the machine, so that CI can compare the website's own step counter with it; see [Trying a program in the browser](#trying-a-program-in-the-browser). |
| `Tools/Decode.lean` | Reads a certified program back from the kernel's environment, so that `bb-check` can print it as an R5RS file. |
| `Tools/Check.lean` | `bb-check`, the trusted checker that the Check job runs. |
| `Tools/Second.lean` | The second kernel check with con-ron, which `bb-check` runs after Lean's kernel accepts. `scripts/test-second-checker.lean` shows in CI that it rejects a false theorem that skipped Lean's kernel. |
| `Tools/Prove.lean`, `Tools/ProveMain.lean` | `bb-prove`, which writes the certificate for a program that comes without a proof. Not trusted: `bb-check` checks what it writes. |
| `Tools/LedgerMain.lean` | `bb-ledger`, the trusted recording tool that the recording job runs. |
| `test-submissions/` | Submissions the checker must accept or reject, run in CI. |
| `.github/workflows/` | `ci.yml` (tests), `submit.yml` (runs in a contributor's fork and calls `check.yml`, which compiles, checks and signs there), `submissions.yml` (from main, every few minutes: checks the signatures and records), `pages.yml` (website), `wake.yml` (starts `submissions.yml` again if it stopped). |
| `scripts/submit.sh` | Sends a submission in from a contributor's computer with one command, from making the fork to the answer. `scripts/test-submit.py` plays it against a stand-in for `gh`. |
| `config/submissions.json` | The pause switch and the limits on taking in submissions; see [Taking in submissions](#taking-in-submissions). |
| `site/`, `scripts/site/` | The static website, its builder and its checks. `site/problems.json` is written by `scripts/problem-facts.lean`; `site/words.json` holds what people write by hand about each problem; see [The website's catalog](#the-websites-catalog). Every problem has an entry there. |

## Machine details chosen while building

- **Registers** are named by natural numbers. A program can use any register it
  names; since every register name is written in the program, the size cap P
  bounds how many registers a program can use. All registers start as the number
  0 unless the problem's input encoding sets them.
- **Numbers** are whole numbers, 0, positive and negative (`$id-6620417203856112`).
  `dec` on 0 gives -1. Vectors only convert to and from numbers 0 or more:
  `toBits` of a negative number, a vector of negative length, and a negative
  position are faults. A cell holds a bit, so `write` faults unless the value is
  0 or 1.
- **Literals.** `const r n` sets a register to a number written in the program.
  The encoding writes `n` in LEB128, so a literal costs bytes in proportion to its
  binary length, and large tables cannot hide in one literal.
- **Equality** `jeq a b t` compares two numbers. Comparing a vector is a fault.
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

Choices made here: statements are operations, sequences, `if` on equality or
inequality of two registers, `fix`, which marks the top of a procedure that
calls itself, and `again`, a jump back to that top. An operation is any
instruction except a jump or `halt` (`Lang.Op`), so a program's control flow is
always the language's own; nothing can embed a raw jump. `(if (= a b) t e)`
costs 1 step beyond its branch when equal and 2 when not, and a call of itself
costs 1. So a procedure of the form `(if (not (= a b)) (begin ... (f)))` costs
2 steps per round and 1 to leave.

Submissions are programs in a subset of R5RS Scheme only (`$id-4920615387310264`,
`$id-6620417203856112`). `Certified` takes a `Scheme.Program`: a procedure name,
the names of its variables (the input first), variable definitions, inner
procedures, the body's forms and the answer variable. `Program.code` translates
it: definitions and body run in order, a procedure call stores its arguments in
its parameters and puts the procedure's statement in place, a procedure that
calls itself becomes `fix`, where each call of itself stores its arguments and
runs `again`, a jump back to the top, then the answer is copied into register 0
and `halt` follows. A declaration costs what storing its value costs, 1 step for a
literal or a variable; defining a procedure costs nothing. There is no stack,
because the only recursion allowed is a procedure calling itself in tail
position.

Procedures calling each other in tail position, which R5RS also allows, are left
out. The machine could do them with jumps, but the proof rules would need a run
that can end at any of several procedures' tops, and a proof about one procedure
could no longer look at it alone. A procedure can still call earlier procedures
anywhere; the call is put in place.

`Program.valid` is a rule check that runs as `decide +kernel` in each
certificate: names are distinct lowercase identifiers that are not words of the
language, a definition uses only the input (R5RS's `letrec` rule), procedures
call only earlier ones, or themselves in tail position, and a call's arguments
can be evaluated in any order with the same result, because none uses a
parameter that the call stores before it.

`scheme! "..."` in `BetterBound/SchemeSyntax.lean` reads the R5RS text while the
file is compiled. The term that comes out contains only numbers, so proofs see
registers by number; each reference file writes out the translated statements
by name and checks them against the program with `decide +kernel`.

### How close it is to R5RS

`Program.render` prints a program as R5RS text, and `prelude` defines
`vector->number` and `number->vector` in R5RS (cell 0 is the least significant
bit; a negative number makes `number->vector` stop with an error, through
`(vector-ref (vector) 0)`, since R5RS has no `error` procedure). CI writes a
range of programs and inputs with `bb-r5rs`, runs them in chibi-scheme with
`-xscheme.r5rs`, and checks that the answer, or the error, is the same as on the
machine (`scripts/test-r5rs.sh`).

The known differences:

- R5RS's `vector-set!` stores any value; the machine stops unless the value is 0
  or 1. A program that stores anything else is never correct, because its run
  faults, so this never affects an accepted program. The test includes such a
  program and expects the difference.
- R5RS leaves unspecified what `(if ...)` with no other branch returns, and what
  `set!` and `vector-set!` return. A program never uses those values: the answer
  is always a variable.
- Running out of a step limit has no R5RS counterpart; the machine's step count
  is the cost, not part of the answer.

## Problem versions

A problem id names one problem: its task, distribution, size cap, encoding and
machine. A change to any of these that could make a record untrue makes a new problem with
a new id (`$id-6026127333167647`). The code of earlier problems is not kept
(`$id-3920471865526147`), but their records are (`$id-5730659167135669`).

`scripts/close-problem.py` closes a problem's board. It moves the problem's entries from
`site/problems.json` and `site/words.json` to `site/closed.json`, with the date, the reason,
the problem it goes on as, and the commit of main that defines it for the last time. The
ledger and the submissions stay where they are on the data branch, and the check that the
records add up covers them. The website keeps the problem's page without anything that
invites a submission, and a pull request for a closed problem is told why it is closed.

`config/site.json` says whether the trial before the public launch is on
(`$id-0500786991091258`). On launch day, set `trial` to false: the notes on the website and in
the agents' text files go away by themselves. Then take the sentence about it out of
`README.md`, `CONTRIBUTING.md` and `docs/submitting.md`.

## The sorting problems

`sort-bytes` takes a list of bytes, each 8 bits stored least significant first,
one after another in the input vector, and asks for the same bytes in order of
value. Lists have 1,000 bytes on average (`Lists.geomUniform Byte 1000`): the
length is n with probability (1/1001)(1000/1001)^n, and all lists of one length
are equally likely. Long lists make the sorting method matter: a method that
takes about n² steps falls far behind one that takes about n. The reference
program is bubble sort: one pass for each byte, each comparing every pair of
neighbours from the top bit down and swapping them bit by bit when they are out
of order. Its proof gives at most 155 n² + 14 steps. Under the distribution the
mean of n is 1,000 and the mean of n² is 2,001,000 (`Lists.expect_poly`), so
B₀ = 155 · 2,001,000 + 14 = 310,155,014. Comparing and swapping two neighbours,
with their proofs, are in `SortBytes/Swaps.lean`, so other sorting programs can
use them.

`sort-bytes-low-memory` is the same problem with `Behaves` set to `LogMemory`
(`$id-2581742747057230`). The same bubble sort is its reference program, with
the same B₀, so the two boards show what the limit costs.

## Choosing inputs so that a list of answers does not win

A program may hold any constant that fits in the size cap, so a problem whose
likely inputs are few can be won by writing their answers into the program. These
choices keep that from ending a board:

* `rule-30` and `abundant-number` have mean 100,000. A table of answers that fits
  in 10,240 bytes ends well before that, and the inputs beyond it cost the most,
  so the method decides the score.
* `sum-of-three-squares` has mean 1,000,000,000, although Legendre's theorem
  answers it in a few steps. A proof can also check a range of inputs one by one,
  or many at once with operations on huge numbers, and leave the rest to a slow
  search. A range that covers the likely inputs has to be too long for that, or
  nobody would need the theorem.
* `twin-primes-between-squares` asks about the numbers between n · n and (n + 1) · (n + 1), not
  between n and 2 n, because one known pair answers the second question for every
  n from half of it up. Between squares each n needs its own pair. A proof can
  still check many pairs at once, with one identity about a product of all of them:
  131,072 values of n took about 4 % of the budget. So the mean is 1,000,000,000,
  where a million pairs settle one input in a thousand.
* A problem that asked for perfect numbers was dropped, because comparing the
  input with 6, 28, 496 and 8,128 settles every input that matters.
* Half the rows of `palindrome` are made to be palindromes. In a random row the
  first few bits nearly always settle the answer.
* `three-in-a-row` and `repair-bit` have 512 and 128 inputs on purpose. The
  kernel can run a program on all of them, so a proof needs no argument about
  loops, and what is left is how few looks are enough.

`repeated-number-in-place` is `repeated-number` for programs that make no vector
(`MakesNoVector`). A limit on how memory grows, as `sort-bytes-low-memory` has,
would not do here: a table with one bit for each of the 65,536 numbers has a
fixed size, so a growing limit has to allow it for long enough lists.

## Memory limits

`BetterBound.Space` measures a run's extra memory as `State.made`, the cells of
every vector the run has made plus one for each vector, added to `State.widest`,
the most binary digits of any number put in a register, once for each register. These
choices:

* **The input is free.** The vectors and numbers a problem puts in the machine
  before the run do not count, and writing to the input's cells costs nothing.
* **Vectors are never freed,** as on the machine, so a vector made and dropped
  still counts. A vector counts one more than its cells, so making many empty
  vectors is not free either.
* **Every register counts, at the width of the widest number.** Following each register
  by itself would make proofs long, and one count of the widest number says enough when it
  is multiplied by the number of registers (`registers`, `memoryOf`). Counting it only once
  would not: a program can have hundreds of registers, so 23 numbers of 350 digits could
  hold a copy of a list of 1,000 bytes, and 256 counters could stand in for a table. A number's sign is ignored. A reference to a vector counts
  nothing in the register; its vector is in `made`.
* **Both counts only grow,** so bounding them where a run halts bounds the whole
  run (`memoryWithin_of_halted`). The machine updates them in `exec` through
  `widen`, which is kept opaque to `simp` so that proofs about steps do not slow
  down.
* **The problem names the constant.** `sort-bytes-low-memory` allows 64 for each digit.
  Its limit used to let the program choose. Then a program could sort every list of up to
  32,767 bytes with a full copy and only longer ones in place, call the size of that copy
  its constant, and hold the board with a program that uses a lot of memory on
  practically every list. 64 is far below the 8,000 bits of a list of 1,000 bytes and far
  above the 4 that the starting program needs.
* **Logarithmic means the digits of the size, plus one** (`digitsPlusOne`), so an
  empty list or a list of one byte may still use a fixed amount of memory.
* **Packing is refused.** A program that turns its input into one number holds
  as many digits as the input has bits, and no constant makes that logarithmic
  (`BetterBoundTests/Space.lean`).

## The proof-checking budget

The budget is counted in kernel heartbeats, Lean's deterministic count of the
kernel's memory allocations, in units of one thousand, as Lean's own
`maxHeartbeats` option is. `bb-check` stops once the budget is spent. The count does not
see arithmetic on huge numbers, which costs time and few small allocations. What stops a
proof that lives on that is the 40 minutes that the check may take, so a problem's inputs
have to be out of reach of a machine that runs for that long, and not only of the budget.
`contains-one` sets 100,000 (thousand); the faster test submission needs about 170.
`sort-bytes` sets 2,000,000, because a sorting proof is much longer. Heartbeat counts can change between
Lean versions, which is one more reason to pin the
toolchain.

## Programs as Scheme files on the website

Every program on the website can be viewed and downloaded as one R5RS file: a
comment saying what it is and how to call it, `prelude` (the R5RS definitions of
`vector->number` and `number->vector`), then the program. `Program.file` writes
it, so the file a visitor gets is the one CI tests.

For a submission, `bb-check` writes the file. After it accepts a certificate
`Certified P p num den`, `Tools/Decode.lean` reduces `p` with the kernel, one
constructor at a time, and reads it as a `Scheme.Program`; nothing from the
submission runs. So the file shows the program that was certified, not text
copied from the submitted Lean file, which could differ. The recording job
stores it as `program.scm` beside the submitted file on the data branch. A
certified program that cannot be read back this way is rejected, so every record
has its file. Next to it, `signature.json` is GitHub's signature on the verdict, about 13 kB:
the bundle that `gh attestation verify --bundle` reads. Without it the signature would go when
the submitter deletes the fork. The first three records were made before results were signed.
The compiled text is not kept: a sorting proof's is up to 0.4 MB when packed, every run
fetches the whole data branch, and `scripts/reproduce.sh` makes the text again from the file.

For every problem's reference program, `scripts/problem-facts.lean` writes the file, and CI fails if the
committed ones are out of date. CI runs every such file, unchanged, in chibi-scheme's R5RS
mode, including the files `bb-check` wrote for the accepted test submissions, and compares
each answer with the proved reference program's (`scripts/test-program-files.py`).

## The agent and model on the boards

A submission may name its agent and model in `-- agent:` and `-- model:` lines at the
top of its file (`$id-0554163682329285`). `scripts/made_with.py` is the only reader. The
names stay in the file and are not copied into the ledger or the verdict: the signed
result names the file by its SHA-256, so it covers them, and the website's build reads
them from the file on the data branch. `site.json` gives every submission `agent`
and `model`, null when the file names none. In a file that is Scheme, the comment mark
is `;`.

The names are untrusted text. The reader lets through at most 40 characters from a set
without markup, quotes, `@` or `#`, refuses `//`, and leaves out a name that does not fit
without refusing the submission. The site escapes them, never makes them links, and
says that nobody checks them. `agents.txt` and the files for each problem do not repeat
them, so they cannot carry a message to a reading agent. The placeholders in the
site's template, `agents.txt` and the pull request template have angle brackets, so a
copied one is left out and credits nobody.

The percent that a record fell (`$id-8686670789472698`) is worked out in the browser from the
exact record before and after (`percent` in `site/js/num.js`), and is not stored. It
has one decimal, two below 1%, and more above 99.9%, so that a tiny cut never shows
as 0% and a huge one never as 100%.

## Where the checks run

The compile and the check run in the contributor's own fork, on their GitHub
account, so a crowd of submissions does not use up the repository owner's
runners. Usage is charged to the repository a workflow runs in. The fork's
`submit.yml` starts on a push that touches `submissions/` and calls
`ottojung/BetterBound/.github/workflows/check.yml@main`. Because it is a
reusable workflow called by name, GitHub's signing certificate names
Better Bound's `check.yml` and the exact commit of it that ran
(`buildSignerURI`, `buildSignerDigest`), not the fork's own files, and the caller
can change nothing inside it: it takes no inputs, and each job sets its own
permissions, which a caller can only narrow.

- **Identify** reads that commit from GitHub's signed OIDC token
  (`job_workflow_sha`) and finds the one file under `submissions/`, for the
  compile.
- **Compile** runs the submission's Lean code with `contents: read` only. It has
  no `id-token` permission, so nothing it does can be signed. It is skipped only when
  Identify found a `Submission.scm`, which has no Lean code.
- **Check and sign** runs on another machine and does what Identify did again for
  itself. Another job of the same run could be on a machine that the caller owns, so
  nothing that another job says is trusted. It builds `bb-check` and what it needs of the
  trusted library at that commit while the compile is still running, waits for the compile,
  reads only the compiled text, and signs a statement
  with `actions/attest` (predicate type
  `https://ottojung.github.io/BetterBound/attestations/check/v1`) whose subject is
  the submission file it copied itself. The statement holds the problem, id,
  path, the file's SHA-256, the verdict with its R5RS program, the checker
  commit, Lean and Mathlib versions, the compiled text's SHA-256 and the run.
  No job uses a cache that the caller's repository could fill.

A check takes two or three minutes, plus what a long proof needs. Most of that is fetching Lean and
Mathlib. Both jobs build only the modules that the submission imports
(`scripts/ci/modules.py`), about a third of what the whole library needs. The checker says so
if one is missing. Downloads are tried three times and signing twice, so that one hiccup does
not end in a check without a result.

`submissions.yml` records the results (see
[Taking in submissions](#taking-in-submissions)). For each pull request it runs
`scripts/ci/verify.py`, which asks `gh attestation verify` for GitHub's part
(signature, a GitHub-hosted machine, the pull request's head commit in its head
repository, and the signer) and then accepts a result only if:

- the signer is `check.yml` at `refs/heads/main` of ottojung/BetterBound, and nothing
  else. The same file name at another branch, tag, commit or pull request is not the
  check, because everything around it can be different there;
- the head repository belongs to the account that opened the pull request, by numeric
  ids, so a renamed account or a result from someone else's fork does not pass. A fork
  owned by an organization is refused for the same reason;
- the signed file is byte for byte the pull request's, at the same path, problem and id;
- the statement names the commit that signed it, and at that commit everything that
  decides a verdict (`BetterBound/`, `Tools/`, the Lake files, `lean-toolchain`,
  `check.yml`, `predicate.py`) is exactly as on main now.

`scripts/test-verify.py` feeds `verify.py` forged, borrowed, replayed and out-of-date
results, and `scripts/test-check-workflow.py` checks the workflows' triggers,
permissions, checkouts and jobs. Both run in CI. The attestation lives in the fork, and
a public repository's attestations can be read with any token, which CI checks against
another public repository's. No pull request from a real fork on another account has
been seen yet (see the open questions).

What this cannot show is that the compiled text came from the submitted file,
for the same reason as before (see Known limits): the compile ran the
submission's code. That can make the recorded source wrong but never make an
unproved claim pass.

## How a submission is checked

The Compile job writes the submission's declarations in a plain-text form with
`bb-export` (the format is described in `Tools/Export.lean`). The Check job never
loads a compiled file from the submission. `bb-check PROBLEM SUBMISSION.json`:

1. reads the text form with an ordinary JSON reader and rebuilds every name,
   universe level, term and declaration from it. The tables only refer back to
   earlier entries, and the reader refuses forward or out-of-range references,
   unknown entries, huge numbers, files over 512 MB, nesting deeper than the
   format uses, and anything that is not UTF-8 JSON, so a broken or hostile file
   can only be rejected;
2. loads only the trusted modules it names as imports, from the Check job's own build,
   with no environment extensions, so nothing in the submission runs. A module
   that is not in the trusted build stops the check;
3. requires a theorem `BetterBoundSubmission.certificate` whose statement is
   exactly `BetterBound.Certified P program NUM DEN` with NUM and DEN written as
   numbers, and checks that `Certified` and `P` come from the trusted library,
   not from the submission, and from the very modules that define them. This only reads what
   the statement seems to say. The bound's denominator has to divide a million times the
   problem's own denominators, so that the numbers in a ledger stay short;
4. sends every declaration to Lean's kernel under the budget, using a copy of
   Lean's own replay code. A declaration the kernel does not accept, or that
   reuses a name the trusted library already has, rejects the submission;
5. writes the statement again in its own words, from the registered problem, the
   program it will publish and plain numerals, and has the kernel confirm that the
   certificate proves it. This is the statement that counts. In Lean, `7` is notation
   that a file can give another meaning, so a certificate could otherwise show one
   number and prove another;
6. collects every axiom that this statement depends on and accepts only `propext`,
   `Classical.choice` and `Quot.sound`. `sorry` and `native_decide` show up as
   the axioms `sorryAx` and `Lean.ofReduceBool` and are rejected;
7. hands this statement and everything it mentions to a second kernel,
   con-ron (`Tools/Second.lean`, `$id-3569953765213771`). con-ron is a Rust port
   of con-leche, the verified Lean kernel, and is written separately from Lean's
   own C++ kernel. It ships in the bin folder of the pinned Lean toolchain, so
   its version moves with `lean-toolchain`. To feed it, `bb-check` writes the
   environment that Lean's kernel accepted as a module of its own in a temporary
   folder, and the toolchain's `leanexport` writes the certificate's closure in
   lean4export's format. con-ron also checks again every library declaration
   the certificate uses. The submission is accepted only if con-ron accepts too,
   and the verdict's `checkers` field names both kernels.

The Check job also records the SHA-256 of the text form it checked in the verdict, and
the Compile job keeps the file itself as a workflow artifact for 30 days, in the fork.
`scripts/test-hostile.py` runs in CI and feeds the checker 22 broken or hostile
text forms, from cut-off JSON to a proof swapped for its own statement, and checks
that each is rejected for the expected reason. Four of them are the known ways to
slip an entry past a replay: a constructor added to a library type, a recursor
with made-up rules, and a proof that leans on an unsafe or a partial definition,
which are never sent to the kernel. The bug hunt of August 2026 (fixed in Lean
4.33.1) published no reproductions, so it is covered by the second kernel rather
than by test cases: `scripts/test-second-checker.lean` puts a false theorem into
the environment without Lean's kernel, as a kernel bug would, and checks that
con-ron rejects it.

## Programs without a proof

Where a problem has few inputs, a submission may be a Scheme program alone,
`Submission.scm`. The registry's `inputsRun` says how many inputs
that takes, and is 0 for every problem that needs a proof.

**Nothing about trust changes.** Better Bound's own tool writes the certificate, and
`bb-check` judges it as if a person had written it: the statement is the same
`Certified P program NUM DEN`, both kernels check it under the problem's budget, and it
rests on the three standard axioms only. There is no `native_decide`: the kernels run the
program on every input themselves.

- A problem's `Task.lean` gives a `Listing`: how many inputs there are, each input,
  and its one right answer. Beside the problem, `everyInput : listing.Covers problem`
  proves that the listing has every input of the problem exactly once, that all are
  equally likely, that each listed answer is correct by the problem's own definition, and
  that the problem asks for nothing more. Only problems of that shape can use this.
- `Listing.passes` runs a program on the whole listing. It follows the program's
  statement and keeps the registers and the step count as digits of one large number,
  because the kernels compute with large numbers directly. Running the machine's own
  definition took the kernel about 25 seconds for the 256 inputs of `sort-four`; this
  takes about 4. `passes_spec` proves that when it says yes, the machine halts with
  the right answer on every input and the average of its steps is at most NUM/DEN.
- `Listing.Covers.certify` turns that into the certificate.

In the workflow, `bb-prove` runs in the Check job, before the library is built, on the
submitted text. It reads the text with the same reader as `scheme! "..."` and never runs it
as Lean code. It first runs the program with compiled code, which gives an answer in a
second or two. If something is wrong it prints a verdict that names the first input
that failed, and that refusal is signed like any other. A mistake in `bb-prove` could
turn a right program away, or write a certificate that the kernels then refuse. It
cannot get a wrong program accepted.

One step costs each kernel about 0.1 ms and 500 to 900 heartbeats, so
`bb-prove` stops at 1,500,000 steps over all inputs together, which is some minutes of
checking. That is room for a few thousand inputs with short runs, not for tens of
thousands. The kernels' run holds a number in 64 bits, so a program that reaches a number of more than
62 binary digits is told that it needs its own proof.

`test-submissions/` has a case for each way this can go: the four newest problems'
reference programs, a program that is wrong on one input of 256, one that never stops,
one that reads outside its row, a text that is not in the language, and a program alone on a
problem with endlessly many inputs.

## Known limits

- **The checked text form is only as faithful as the compiler.** The Check job judges
  exactly the declarations in the text form, and the kernel checks each one, so a
  crafted file can no longer mislead the checker's loader: its worst outcome is
  a rejection, or a crash that leaves no verdict. What a text form cannot show is
  whether it came from the recorded source. A submission whose code made the
  compiler or `bb-export` in the Compile job write something else would be judged on what
  it wrote. That can only make the recorded source wrong, never make an unproved
  claim pass: whatever the text says is checked by the kernel against the trusted
  library. The verdict's SHA-256 makes the mismatch detectable:
  `scripts/reproduce.sh` compiles a recorded source again and compares.
- **Deeply nested terms.** The kernel checks terms recursively, so a term nested
  millions of levels deep could exhaust the checker's stack and crash it. A crash
  gives no verdict, so nothing is signed and nothing is recorded.
- **Names in comments.** A rejection quotes the checker's reason, which can contain names from the submission, inside a code block, so a name such as `@someone` notifies nobody.
- **Crowds.** Anyone can open pull requests. What that can and cannot do is in
  [attacks](attacks.md).
- **One file per submission.** A submission is one file. Larger proofs need
  to fit in it.
- **Lean and Mathlib versions.** Lean v4.37.0, the newest stable release on
  Dec 24, 2026, with Mathlib's matching tag v4.37.0. Lean v4.34.0, used before,
  missed kernel and memory fixes from 4.34.1 and 4.35.0, among them two ways a
  very large input could cause a use-after-free in the kernel. Moving to a newer
  version leaves the records in place (`$id-5730659167135669`). Each verdict names the Lean, the
  Mathlib commit and the two checkers that accepted it, and `checkedBy` names the commit of
  main to go back to, so `scripts/reproduce.sh` can repeat an old check. If a version turns
  out to have let something false through, that is how its records are checked again.

## Taking in submissions

The Submissions workflow (`submissions.yml`, `scripts/ci/submissions.py`) starts every
few minutes by the clock, and when `config/submissions.json` changes on main. No pull
request, comment or other act of a stranger starts it, so nobody has to approve a run,
and only one run goes at a time. It works from main as it is when it starts, and leaves if main
changes.

GitHub starts such runs late and leaves many out: with one clock set to every five minutes they
came about nine minutes apart. So there are two clocks, and a run that finds a check still
running stays for up to ten minutes and looks again as soon as the check ends. It asks every 20
seconds, about five checks at most that are younger than half an hour. A submission is usually
recorded within ten minutes of the push, and often within five.

The tool that adds a record to the ledger is built with Lean once for each version, and kept in
main's cache, which only runs on main can fill. So recording needs no download of Lean.

One run does a fixed amount of work, however many pull requests there are. It asks
GitHub for the open ones, a hundred per request: the oldest thousand, and if there are more
the newest thousand and all that wait. It leaves alone those that touch nothing under
`submissions/`. Then it looks at `looksPerSweep` of the others, for ten minutes at most. New
ones and ones that wait take turns, so neither kind can crowd out the other. At most a quarter of the
looks go to those that wait for their own author. The workflow has a thousand requests to GitHub
an hour, and each run takes only its share of what is left. Among each
kind, every account's first comes before any account's second. Otherwise the order is
random, because a pull request's number or date would be something to collect. The list is
read without the files, and then the files of those that change at most a hundred, so that
one monstrous pull request cannot hide the others. A look reads the file and its signed
result. Every pull request ends, with a comment, recorded or turned
down, and closed. Only these stay open and wait:

| Waits for | Until |
|---|---|
| Its check | The fork's check has a signed result. While the check runs, nothing is said. If it never started, ended without a result, or was made before the checker changed, the pull request gets the label `check needed` and a comment that says what to do, once for each such check and three times at most. It is closed after `waitDays` days. |
| The daily limit | A submission that lowers the record by 1% or more is always recorded. Of all others, an account gets `perAccountPerDay` a day. All accounts together get `othersPerDay` a day that do not beat the record. Accounts are counted by GitHub's number for them, so a new name does not help. The repository's owner has no limit. |
| The others | A result that takes a record waits while another open pull request for that problem was not looked at yet, or was pushed in the last three hours and has a check that was started earlier and is still running, or that ended without a result in the last 20 minutes. This ends an hour after the result was signed. `queue.json` remembers such results for three hours, and the one that was started first goes first. |
| The pause | `paused` is true in `config/submissions.json` on main. Nothing is looked at, and nothing is lost. |

An account can have `openPerAccount` submissions open, and the rest are closed. A file has
at most `maxFileBytes` bytes. When several accepted ones come together, the one whose check
was started first is recorded first, by the time at which GitHub created the run. A run
belongs to one commit, so that is the time of the push, and a faster check gains nothing. A
run that was started again later, or held up, could fetch its content only then, so one that
took more than three hours counts from its signature. A submission's name can be taken only once per problem; a later one with the
same name is stored as `name.PR`, so nobody can block a name. Boards show logins, and a
login can change hands. An account whose login was on a board under another account's number
gets a line of its own, `login#number`.

The run keeps `queue.json` on the data branch for the website, with the first hundred that
wait. A run that stops halfway is finished by the next one: recording the same pull request
twice changes nothing. A pull request that causes an error goes behind the others, is tried
again, and is closed after three times `waitDays` days. The run turns red only when an
accepted submission cannot be recorded, so nobody can send the owner a mail every five
minutes. Every 20 days a run renews its own schedule and that of the Wake workflow, because GitHub turns
schedules off in a repository that saw no change for 60 days. It is not done more often, because it
seems to set the clock anew. Wake (`wake.yml`) has a clock of its own and starts the Submissions workflow when that has not
run for a quarter of an hour, unless it was turned off by hand. Each run also asks whether the newest build of the website worked and is newer than the
records, and otherwise starts another. When GitHub says that a
limit is reached for longer than a minute, the run stops and the next one goes on, and a run
that has few requests left in the hour does less. Before anything is pushed, the records are
checked as in the next section. `scripts/test-ci.py` plays all of this against a stand-in
for GitHub, with a crowd of 800 pull requests among others.

## When the records are damaged

Every change to the records is a commit on the `data` branch, and a ruleset forbids
deleting the branch or rewriting it, so every earlier state is still there. Before the
website is built, `scripts/ci/check_data.py` plays every ledger again from its starting
record and compares it with the files. If something does not add up, the build stops and
the site that is already published stays.

To bring good records back, run `python3 scripts/ci/check_data.py DIR` on a checkout of
`data` to see what is wrong, `git revert` the commits that caused it, push, and start the
Website workflow by hand. A submission that such a revert takes out can be recorded again:
reopen its pull request, and the next run finds its signed result.

A record that turns out to be false is taken off with `scripts/ci/take_down.py`, which judges
every other result on that board again as if the false one had never been there
(`$id-3683362747876557`). The commit says why. Repair the checker first.

## Trying a program in the browser

Every problem's page has a box with a program, an input and a Run button
(`$id-7430915528640917`). The program runs in the visitor's browser and nothing is
sent anywhere. What it shows is one run, or the average of 100 random inputs, and
the page says so: only a certificate about all inputs can change a record. On a
problem that takes a program without a proof, the page runs every input, so its average
is the exact one and it says whether that beats the record.

| File in `site/js/` | What it does |
|---|---|
| `scheme.js` | Reads the Scheme text by the rules of `SchemeSyntax.lean` and `Scheme.lean`, with the same error messages, and translates it into statements as `Lang.lean` does. |
| `machine.js` | Turns the statements into JavaScript that does what `Machine.lean` says and adds up the same prices, steps and extra memory. This runs about a billion steps a second. |
| `inputs.js` | For every problem: how a visitor writes an input, how one is drawn from the problem's distribution, and how an answer reads in words. |
| `attempt.js`, `worker.js` | One press of Run, in a worker of its own, so that the page keeps working and can end the run. It ends by itself after a minute. |
| `tryit.js` | The part of the page. |

The Lean files decide, and `scripts/site/steps.mjs` keeps the JavaScript in step
with them. In CI it takes every reference program, the test submissions and
thousands of programs and damaged texts made at random, runs them on both
machines, and fails unless every answer, step count, memory use, code size and
error agrees. Where the page
runs every input, `scripts/site/test.mjs` checks that the reference program's average
comes out as the starting record that Lean proved. It also checks the examples on the
problems' pages against the proved programs. `scripts/try-program.mjs` runs a file
from the command line in the same way.

**Right answers come from a proved program** (`$id-3867111467613983`): the one that holds the
record, or the starting program where nobody has beaten it. It runs on the same input, and
its steps do not count. The page gives it three seconds. If it needs longer, the page says
that it can't tell. A run on 100 random inputs compares the smallest ones first, and when
the time is up it draws 100 smaller inputs instead, on which the proved program is quick.
That finds most mistakes on the problems whose starting program is too slow for their usual
inputs. In December 2026 those were `rule-30`, `abundant-number`, `sum-of-three-squares`,
`twin-primes-between-squares`, `goldbach` and `erdos-straus`. A faster program on the board
mends it by itself.

A different answer is called wrong only if the problem's `entry` says that every input has
one right answer. Only `erdos-straus` has several. There the page shows both answers and
says that it can't tell.

One more limit exists only in the browser: a vector may have at most 2^25 cells.

## The website's catalog

Every problem has the same fields, with the same meaning, so no tool or page
asks which kind of problem it is (`$id-2122960737500393`). `site/problems.json`,
which `scripts/problem-facts.lean` writes, gives each problem `id`,
`title`, `summary`, `problemConst`, `module`, `initialRecord`, `sizeCap`,
`budget`, `inputsRun`, `forbids` and `oneAnswer`. `site/words.json` gives each problem all of these, and
`scripts/site/test.mjs` checks that every problem has every field, filled:

| Field | Meaning |
|---|---|
| `plain`, `examples`, `likely` | The task in plain words, small examples, and which inputs count most. |
| `start` | Which reference program sets the starting record, and the bound it is proved to take. |
| `rules` | What the problem requires beyond right answers, as a list of a short name and an explanation, such as "Little extra memory". Empty for most problems. |
| `topic` | The group it is listed under, such as "Sorting". |
| `win` | What is most likely to lower the record: `program` (a faster program), `proof` (a mathematical proof) or `both`. |
| `hint` | One or two sentences on where the steps go. |
| `by` | The GitHub account of whoever proposed the problem. |
| `featured`, `first` | The front page's choice of examples, the only place problems are singled out: `featured` on one `program` and one `proof` problem, `first` on problems that suit a first try. |

- The front page says what Better Bound is before it shows any problem. The tape at
  its top is an illustration: it carries no numbers, so it cannot pass for a real
  record. `site/card.png`, the picture that link
  previews show, is the top of that page at 1200 by 630 pixels.
- The support page (`site/js/support.js`, `#/support`) names goals and promises
  nothing: no money rewards exist, and it says so. The machine sizes and the limit
  of 20 jobs on it are GitHub's, from its documentation on Dec 24, 2026.
- The license line stands in `site/index.html` itself, so it shows even when the
  records do not load.
- The logo, `site/favicon.svg`, is that tape: the part up to the red line is the
  record, the hatched part has been cut off. The page header, the README and the
  link picture use the same file, and `site/icon.png` is the square version for
  phones. Pages do not explain their own drawings or say where their data is from.
- Up to 8 problems show as a plain list. Beyond that the catalog page adds a
  search box and filters, and the front page shows six, one of each topic before a second of any.
- The search and the filters live in the address (`#/problems?topic=Sorting`), so
  a narrowed list can be shared.
- The queue page shows `queue.json` from the data branch, with the pause and
  the daily limit as `config/submissions.json` has them.
- `scripts/site/agent_text.py` writes `agents.txt` and `agents/<id>.txt` into the
  built site, from the same data. The line that people copy for an agent points
  there. The text tells the agent to ask its person before it opens a pull request.
