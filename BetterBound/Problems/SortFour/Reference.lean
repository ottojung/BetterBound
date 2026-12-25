import BetterBound.SchemeSyntax
import BetterBound.Problems.SortFour.Task

/-!
# The reference program for `sort-four`

Bubble sort with six compare-and-swap steps: positions (0, 1), (1, 2), (2, 3),
then (0, 1), (1, 2), then (0, 1). Each step compares two neighbouring numbers by
their upper bits, and by their lower bits when the upper bits are equal, and
swaps them bit by bit if the first is larger. It never stops early. This file
uses only Lean's core library.
-/

namespace BetterBound.Problems.SortFour

open BetterBound BetterBound.Scheme

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (sort-four row)
  (define q 0)
  (define hi-a 0)
  (define hi-b 0)
  (define a 0)
  (define b 0)
  (define bigger 0)
  (define one 1)
  (define (exchange pos)
    (set! q (+ pos 2))
    (set! hi-a (+ pos 1))
    (set! hi-b (+ pos 3))
    (set! a (vector-ref row hi-a))
    (set! b (vector-ref row hi-b))
    (set! bigger 0)
    (if (= a b)
        (begin
          (set! a (vector-ref row pos))
          (set! b (vector-ref row q))
          (if (not (= a b))
              (set! bigger a)))
        (set! bigger a))
    (if (= bigger one)
        (begin
          (set! a (vector-ref row pos))
          (set! b (vector-ref row q))
          (vector-set! row pos b)
          (vector-set! row q a)
          (set! a (vector-ref row hi-a))
          (set! b (vector-ref row hi-b))
          (vector-set! row hi-a b)
          (vector-set! row hi-b a))))
  (exchange 0)
  (exchange 2)
  (exchange 4)
  (exchange 0)
  (exchange 2)
  (exchange 0)
  row)"

end BetterBound.Problems.SortFour
