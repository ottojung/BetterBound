import BetterBound.Reader
import BetterBound.Problems.CountOnes.Task

/-!
# The reference program for `count-ones`

It looks at one place after another and counts. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.CountOnes

/-- The reference program. -/
def reference : Program := scheme! "
; look at place i, then at the ones after it
(define (look bits i count)
  (if (= i 8)
      count
      (look bits (+ i 1) (if (vector-ref bits i) (+ count 1) count))))

(define (count-ones bits)
  (look bits 0 0))"

end BetterBound.Problems.CountOnes
