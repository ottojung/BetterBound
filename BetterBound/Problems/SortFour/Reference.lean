import BetterBound.Reader
import BetterBound.Problems.SortFour.Task

/-!
# The reference program for `sort-four`

Bubble sort: it puts neighbours in order six times, which brings the largest number to the end,
then the second largest, then the third. It never stops early. This file uses only Lean's core
library.
-/

namespace BetterBound.Problems.SortFour

/-- The reference program. -/
def reference : Program := scheme! "
; swap the numbers in cells i and j if the first is larger
(define (order xs i j)
  (let* ((a (vector-ref xs i))
         (b (vector-ref xs j)))
    (if (< b a)
        (begin
          (vector-set! xs i b)
          (vector-set! xs j a)))))

(define (sort-four xs)
  (order xs 0 1)
  (order xs 1 2)
  (order xs 2 3)
  (order xs 0 1)
  (order xs 1 2)
  (order xs 0 1)
  xs)"

end BetterBound.Problems.SortFour
