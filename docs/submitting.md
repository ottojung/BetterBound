# Submitting

A submission is a pull request against `main` that adds exactly one file:

    submissions/<problem>/<id>/Submission.lean

`<problem>` is a problem id from `BetterBound/Registry.lean`: `contains-one`
or `sort-bytes`. `<id>` is your choice: lowercase letters, digits and dashes, at
most 40 characters, not yet used for that problem.

## What the file proves

The file imports the problem's module and proves one theorem,
`BetterBoundSubmission.certificate`, whose statement is exactly

    BetterBound.Certified <problem> <program> NUM DEN

with `NUM` and `DEN` written as numbers. `Certified` bundles everything the
rules ask for: the program fits the size cap, it halts with a correct answer on
every valid input, and its score, the expected number of steps under the
problem's distribution, is at most NUM/DEN.

The program can be new, or an existing one with a better proof. For example, a
faster program for `contains-one` (the full proof is in
[test-submissions/contains-one/tonum](../test-submissions/contains-one/tonum/Submission.lean)):

```lean
import BetterBound.Problems.ContainsOne

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

def program : Program := [
  .toNum 1 0, .const 2 0, .jeq 1 2 5, .const 0 1, .halt, .const 0 0, .halt ]

theorem spec (x : List Bool) : ∃ f, (run program f (init x)).status = .halted ∧
    (run program f (init x)).steps ≤ 2 * x.length + 5 ∧
    Correct x (run program f (init x)) := by
  ...

theorem certificate : Certified problem program 7 1 :=
  certify_of_linear program 2 5 (by decide) spec

end BetterBoundSubmission
```

For `sort-bytes`, `certify_of_quadratic` turns a bound of `a n² + b n + c`
steps on n bytes into a score of `3a + b + c`.
[test-submissions/sort-bytes/tighter](../test-submissions/sort-bytes/tighter/Submission.lean)
proves a sharper bound for the reference program, 564 instead of 648.

## Writing the program in the language

`BetterBound.Lang` translates a Scheme-like language into machine instructions.
A construct costs exactly the instructions it translates to, and the rules of
`Big` say how many:

```lean
open BetterBound.Lang

def body : Stmt := [bb| (begin
  (vector-length 1 0) (const 2 0)
  (while (≠ 2 1) (vector-ref 3 0 2) (inc 2))) ]

def program' : Program := program body
```

`program_run` turns a `Big body (init x) t` derivation into a halting run that
pays `t.steps + 1` steps, so a proof reasons with loops and branches and never
with jump targets. The reference program in
[`SortBytes/Reference.lean`](../BetterBound/Problems/SortBytes/Reference.lean)
shows the style.

## Checking it yourself first

With [Lean installed through elan](https://lean-lang.org/install/):

    lake exe cache get
    lake build
    scripts/check-submission.sh contains-one path/to/Submission.lean

This prints the same verdict that CI would.

## What CI does

1. **Job A** compiles the file on a fresh GitHub machine that cannot write to
   the repository, and writes its declarations as text.
2. **Job B** rebuilds the trusted library itself, reads that text without
   running or loading anything from the submission, and sends every declaration
   to Lean's kernel under the problem's proof-checking budget.
   It checks the statement and the axioms. Only `propext`, `Classical.choice`
   and `Quot.sound` are allowed, so `sorry`, `native_decide` and added axioms
   are rejected.
3. **Job C**, the only job that can write, records an accepted submission on the
   `data` branch: your file, its verdict and the problem's updated ledger. It
   credits the points to the GitHub account that opened the pull request,
   comments the result and closes the pull request. The website then rebuilds.

If the submission is rejected, the bot comments why. Push a fix to the same pull
request to have it checked again.

A submission whose bound does not beat the current record is still recorded,
with 0 points.
