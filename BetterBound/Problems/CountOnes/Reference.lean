import BetterBound.SchemeSyntax
import BetterBound.Problems.CountOnes.Task

/-!
# The reference program for `count-ones`

It goes along the row, one bit after another, and adds 1 for each 1. This file uses
only Lean's core library.
-/

namespace BetterBound.Problems.CountOnes

open BetterBound

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (count-ones row)
  (define end 8)
  (define one 1)
  (define pos 0)
  (define bit 0)
  (define count 0)
  (define (look)
    (if (not (= pos end))
        (begin
          (set! bit (vector-ref row pos))
          (if (= bit one)
              (set! count (+ count 1)))
          (set! pos (+ pos 1))
          (look))))
  (look)
  count)"

end BetterBound.Problems.CountOnes
