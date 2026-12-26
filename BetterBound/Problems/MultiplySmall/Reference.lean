import BetterBound.SchemeSyntax
import BetterBound.Problems.AddTwo.Task

/-!
# The reference program for `add-two`

It reads the bits one after another, and adds what each 1 is worth: 1, 2, 4 or 8.
This file uses only Lean's core library.
-/

namespace BetterBound.Problems.AddTwo

open BetterBound

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (add-two row)
  (define one 1)
  (define bit 0)
  (define sum 0)
  (define (read cell)
    (set! bit (vector-ref row cell)))
  (read 0)
  (if (= bit one) (set! sum (+ sum 1)))
  (read 1)
  (if (= bit one) (set! sum (+ sum 2)))
  (read 2)
  (if (= bit one) (set! sum (+ sum 4)))
  (read 3)
  (if (= bit one) (set! sum (+ sum 8)))
  (read 4)
  (if (= bit one) (set! sum (+ sum 1)))
  (read 5)
  (if (= bit one) (set! sum (+ sum 2)))
  (read 6)
  (if (= bit one) (set! sum (+ sum 4)))
  (read 7)
  (if (= bit one) (set! sum (+ sum 8)))
  sum)"

end BetterBound.Problems.AddTwo
