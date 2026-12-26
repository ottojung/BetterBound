import BetterBound.Reader
import BetterBound.Problems.MultiplySmall.Task

/-!
# The reference program for `multiply-small`

It adds the first number as often as the second one says. This file uses only Lean's core
library.
-/

namespace BetterBound.Problems.MultiplySmall

/-- The reference program. -/
def reference : Program := scheme! "
; add a to sum, so many times
(define (add-up a times sum)
  (if (= times 0)
      sum
      (add-up a (- times 1) (+ sum a))))

(define (multiply-small a b)
  (add-up a b 0))"

end BetterBound.Problems.MultiplySmall
