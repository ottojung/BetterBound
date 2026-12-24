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
a number that never reached 1 it would run forever. On Lean's machine it takes
about 63.2 steps on average: 8 steps on 1, 21 on 2, 230 on 3, 255 on 6, and so
on, weighted by the problem's probabilities, over every number below 27, which
covers all but 2⁻²⁶ of the probability. The problem's starting record stays the
declared 68. This file uses only Lean's core library.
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

end BetterBound.Problems.Collatz
