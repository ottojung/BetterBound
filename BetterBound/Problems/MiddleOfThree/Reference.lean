import BetterBound.Reader
import BetterBound.Problems.MiddleOfThree.Task

/-!
# The reference program for `middle-of-three`

The middle number is the larger of two: the smaller one of the first two, and the smaller one of
the third and the larger of the first two. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.MiddleOfThree

/-- The reference program. -/
def reference : Program := scheme! "
(define (smaller a b)
  (if (< a b) a b))

(define (larger a b)
  (if (< a b) b a))

(define (middle-of-three a b c)
  (larger (smaller a b)
          (smaller (larger a b) c)))"

end BetterBound.Problems.MiddleOfThree
