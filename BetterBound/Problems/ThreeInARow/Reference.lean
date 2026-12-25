import BetterBound.SchemeSyntax
import BetterBound.Problems.ThreeInARow.Task

/-!
# The reference program for `three-in-a-row`

It looks at all eight lines, one after another, and never stops early. This file
uses only Lean's core library.
-/

namespace BetterBound.Problems.ThreeInARow

open BetterBound BetterBound.Scheme

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (three-in-a-row board)
  (define one 1)
  (define stone 0)
  (define won 0)
  (define (look a b c)
    (set! stone (vector-ref board a))
    (if (= stone one)
        (begin
          (set! stone (vector-ref board b))
          (if (= stone one)
              (begin
                (set! stone (vector-ref board c))
                (if (= stone one)
                    (set! won 1)))))))
  (look 0 1 2)
  (look 3 4 5)
  (look 6 7 8)
  (look 0 3 6)
  (look 1 4 7)
  (look 2 5 8)
  (look 0 4 8)
  (look 2 4 6)
  won)"

end BetterBound.Problems.ThreeInARow
