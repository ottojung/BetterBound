import BetterBound.Problems.Collatz.Task

/-!
# The reference program for `collatz`

It follows the sequence step by step, using only what the language has: adding
and taking away small numbers and comparing. To halve n it counts n down by 2
while counting a second number up by 1, which also tells whether n was even.
For an odd n = 2h + 1 it builds 3n + 1 = 6h + 4 by adding 6 for each of the h.
It answers 1 once it reaches 1.

It is the problem's reference program, like every problem's, but it is not
certified: proving that it stops on every number is the Collatz conjecture. On
a number that never reached 1 it would run forever.

As for every problem, the starting record is the reference program's score
(`$id-5198616055601012`). Here it cannot be proved, so it is measured on Lean's
machine by `startingRecord`: run the program on every number from 1 to 80, weight
the steps on n by n's probability 1/2^n, add them up, and round up to a whole
number of steps. The numbers above 80 have probability 2⁻⁸⁰ together and are
left out. The sum is about 63.17 (8 steps on 1, 21 on 2, 230 on 3, 255 on 6, and
so on), so the starting record is 64. CI runs `startingRecord` and fails if the
registry says anything else (`bb-r5rs --starting-record`), so a changed program
changes the record. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Collatz

open BetterBound BetterBound.Scheme

/-- The reference program: follow the sequence until it reaches 1. -/
def reference : Scheme.Program := scheme! "
(define (collatz n)
  (define m n)
  (define h 0)
  (define zero 0)
  (define one 1)
  (define answer 1)
  (define (halve)
    (if (not (= m zero))
        (if (not (= m one))
            (begin
              (set! m (- m 2))
              (set! h (+ h 1))
              (halve)))))
  (define (grow)
    (if (not (= h zero))
        (begin
          (set! h (- h 1))
          (set! n (+ n 6))
          (grow))))
  (define (follow)
    (if (not (= n one))
        (begin
          (set! m n)
          (set! h zero)
          (halve)
          (if (= m zero)
              (set! n h)
              (begin
                (set! n 4)
                (grow)))
          (follow))))
  (follow)
  answer)"

/-- The reference program follows the rules of the language. -/
theorem reference_valid : reference.valid = true := by decide +kernel

/-- On 6 it follows 6, 3, 10, 5, 16, 8, 4, 2, 1 and answers 1 after 255 steps. -/
example : (run reference.code 1000 (init 5)).status = .halted ∧
    (run reference.code 1000 (init 5)).steps = 255 ∧
    (run reference.code 1000 (init 5)).regs 0 = .num 1 := by decide +kernel

/-- How many numbers `startingRecord` runs the program on. -/
def measuredUpTo : Nat := 80

/-- The reference program's steps on the number `n`, if it answers 1 within
`fuel` steps. -/
def stepsOn (fuel n : Nat) : Option Nat :=
  let s := run reference.code fuel (init (n - 1))
  if s.status = .halted ∧ s.regs 0 = .num 1 then some s.steps else none

/-- The reference program's average steps over 1 to `measuredUpTo`, each number
`n` weighted by 1/2^n, rounded up; `none` if it does not answer 1 on one of them
within the fuel, a million steps on each number (the longest, 63, takes about
410,000). -/
def startingRecord (fuel : Nat := 1000000) : Option Nat := do
  let N := measuredUpTo
  let mut total := 0
  for n in List.range' 1 N do
    total := total + (← stepsOn fuel n) * 2 ^ (N - n)
  return (total + 2 ^ N - 1) / 2 ^ N

end BetterBound.Problems.Collatz
