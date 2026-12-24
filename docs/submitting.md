# Submitting

A submission is a pull request against `main` that adds exactly one file:

    submissions/<problem>/<id>/Submission.lean

`<problem>` is the id of an open problem from `BetterBound/Registry.lean`:
`contains-one-v2` or `sort-bytes-v2`. The first versions, `contains-one` and
`sort-bytes`, are closed and turn every submission away. `<id>` is your choice: lowercase letters, digits and dashes, at
most 40 characters, not yet used for that problem.

## What the file proves

The file imports the problem's module and proves one theorem,
`BetterBoundSubmission.certificate`, whose statement is exactly

    BetterBound.Certified <problem> <program> NUM DEN

with `NUM` and `DEN` written as numbers. `<program>` is a program in the Scheme
language, of type `BetterBound.Lang.Scheme`. A list of machine instructions is
not one, so a file that certifies such a list does not compile. `Certified`
bundles everything the rules ask for: the program's machine code fits the size
cap, it halts with a correct answer on every valid input, and its score, the
expected number of steps under the problem's distribution, is at most NUM/DEN.

The program can be new, or an existing one with a better proof. For example, a
faster program for `contains-one-v2` (the full proof is in
[test-submissions/contains-one-v2/tonum](../test-submissions/contains-one-v2/tonum/Submission.lean)):

```lean
import BetterBound.Problems.ContainsOne

open BetterBound BetterBound.Lang BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

scheme_variables bits number answer

def program : Scheme := [scheme|
  (define (containsOne bits)
    (set! number (vector->number bits))
    (when (not (= number answer))
      (set! answer 1))
    answer) ]

theorem spec (x : List Bool) : ∃ f, (run program.code f (init x)).status = .halted ∧
    (run program.code f (init x)).steps ≤ 2 * x.length + 6 ∧
    Correct x (run program.code f (init x)) := by
  ...

theorem certificate : Certified problem program 8 1 :=
  certify_of_linear program 2 6 (by decide) spec

end BetterBoundSubmission
```

For `sort-bytes-v2`, `certify_of_quadratic` turns a bound of `a n² + b n + c`
steps on n bytes into a score of `3a + b + c`.
[test-submissions/sort-bytes-v2/tighter](../test-submissions/sort-bytes-v2/tighter/Submission.lean)
proves a sharper bound for the reference program, 564 instead of 648.

## The language

`scheme_variables` names the program's variables. Each name is one register of
the machine, numbered in the order given, from 0. Every variable starts at 0,
except that the problem puts its input in register 0.

`(define (name input) form ... answer)` is a whole program. It starts by copying
register 0 into `input` and ends by copying `answer` into register 0, where the
problem reads the answer. Each copy costs one step and is left out when the
variable is register 0 already.

The forms, with what each costs beyond the forms inside it:

| Form | Steps |
|---|---|
| `(set! x 5)`, `(set! x y)` | 1 |
| `(set! x (+ x k))`, `(set! x (- x k))` | k (`-` stops at 0) |
| `(set! x (+ y k))` | k + 1 |
| `(set! v (make-vector n))` | 1 + 2n |
| `(set! b (vector-ref v i))`, `(vector-set! v i b)` | 1 |
| `(set! n (vector-length v))` | 1 |
| `(set! n (vector->number v))`, `(set! v (number->vector n))` | 1 + 2 × the number of bits |
| `(begin form ...)` | 0 |
| `(if (= a b) then else)` | 1 if equal, 2 if not |
| `(if (not (= a b)) then else)` | 2 if not equal, 1 if equal |
| `(when c form ...)` | as `(if c (begin form ...) (begin))` |
| `(while (not (= a b)) form ...)` | 2 per round, 1 to leave |
| `(while (= a b) form ...)` | 2 per round, 2 to leave |
| `(piece)` | what the statements of `piece` cost |

A piece is a statement defined on its own, `def piece : Stmt := [scheme| ... ]`,
and used inside another as `(piece)`. Its statements are put in its place, so
using it costs nothing extra. A vector cell holds one bit; `vector-set!` stores
1 if `b` is not 0. Conditions compare two variables that hold numbers.

`Scheme.run` turns a `Big program.main (init x) t` derivation into a halting run
that pays `t.steps + 1` steps, so a proof reasons with `Big`'s rules for loops
and branches and never with jump targets. The reference programs in
[`ContainsOne/Reference.lean`](../BetterBound/Problems/ContainsOne/Reference.lean)
and [`SortBytes/Reference.lean`](../BetterBound/Problems/SortBytes/Reference.lean)
show the style.

## Checking it yourself first

With [Lean installed through elan](https://lean-lang.org/install/):

    lake exe cache get
    lake build
    scripts/check-submission.sh contains-one-v2 path/to/Submission.lean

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
