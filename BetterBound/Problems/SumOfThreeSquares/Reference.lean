import BetterBound.Reader
import BetterBound.Problems.SumOfThreeSquares.Task
namespace BetterBound.Problems.SumOfThreeSquares

/-- The reference program. -/
def reference : Program := scheme! "
; is n a square? Take away 1, 3, 5, ... and see whether exactly 0 is left
(define (square? n odd)
  (if (< 0 n)
      (square? (- n odd) (+ odd 2))
      (= n 0)))

; try every first square that fits into n. What is left must be a square
(define (two-squares? n odd found)
  (if (< n 0)
      found
      (two-squares? (- n odd) (+ odd 2) (if (square? n 1) #t found))))

; the same, but what is left must be a sum of two squares
(define (three-squares? n odd found)
  (if (< n 0)
      found
      (three-squares? (- n odd) (+ odd 2) (if (two-squares? n 1 #f) #t found))))

(define (sum-of-three-squares n)
  (three-squares? n 1 #f))"
end BetterBound.Problems.SumOfThreeSquares
