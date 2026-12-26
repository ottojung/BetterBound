import BetterBound.Reader
import BetterBound.Problems.GreatestCommonDivisor.Task
namespace BetterBound.Problems.GreatestCommonDivisor

/-- The reference program. -/
def reference : Program := scheme! "
; take the smaller number away from the larger one until one of them is 0
(define (greatest-common-divisor a b)
  (if (= a 0)
      b
      (if (= b 0)
          a
          (if (< a b)
              (greatest-common-divisor a (- b a))
              (greatest-common-divisor (- a b) b)))))"
end BetterBound.Problems.GreatestCommonDivisor
