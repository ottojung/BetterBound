import BetterBound.Reader
import BetterBound.Problems.RepairBit.Task

/-!
# The reference program for `repair-bit`

It finds the groups with an odd number of `#t`. Their first places are 1, 2 and 4, and they add
up to the place that was flipped. The program flips it back in the vector it was given. This
file uses only Lean's core library.
-/

namespace BetterBound.Problems.RepairBit

/-- The reference program. -/
def reference : Program := scheme! "
; is exactly one of a and b #t?
(define (differ? a b)
  (if a
      (if b #f #t)
      b))

; is the number of #t in these four cells odd?
(define (odd-group? row a b c d)
  (differ? (differ? (vector-ref row a) (vector-ref row b))
           (differ? (vector-ref row c) (vector-ref row d))))

; cells are numbered from 0, so place 1 is cell 0
(define (wrong-place row)
  (+ (if (odd-group? row 0 2 4 6) 1 0)
     (+ (if (odd-group? row 1 2 5 6) 2 0)
        (if (odd-group? row 3 4 5 6) 4 0))))

(define (repair-bit row)
  (let* ((place (wrong-place row)))
    (if (< 0 place)
        (vector-set! row (- place 1) (if (vector-ref row (- place 1)) #f #t)))
    row))"

end BetterBound.Problems.RepairBit
