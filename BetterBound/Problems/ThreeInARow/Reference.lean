import BetterBound.Reader
import BetterBound.Problems.ThreeInARow.Task

/-!
# The reference program for `three-in-a-row`

It looks at the eight lines one after another and stops at the first one that is full. This
file uses only Lean's core library.
-/

namespace BetterBound.Problems.ThreeInARow

/-- The reference program. -/
def reference : Program := scheme! "
; are there stones on the squares a, b and c?
(define (full? board a b c)
  (if (vector-ref board a)
      (if (vector-ref board b)
          (vector-ref board c)
          #f)
      #f))

(define (across? board)
  (if (full? board 0 1 2)
      #t
      (if (full? board 3 4 5)
          #t
          (full? board 6 7 8))))

(define (down? board)
  (if (full? board 0 3 6)
      #t
      (if (full? board 1 4 7)
          #t
          (full? board 2 5 8))))

(define (diagonal? board)
  (if (full? board 0 4 8)
      #t
      (full? board 2 4 6)))

(define (three-in-a-row board)
  (if (across? board)
      #t
      (if (down? board)
          #t
          (diagonal? board))))"

end BetterBound.Problems.ThreeInARow
