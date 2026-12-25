import BetterBound.SchemeSyntax
import BetterBound.Problems.MiddleOfThree.Task

/-!
# The reference program for `middle-of-three`

It adds up the bits of each number, and then counts from 0 until it has met two of
the three numbers. The second one it meets is the middle one. This file uses only
Lean's core library.
-/

namespace BetterBound.Problems.MiddleOfThree

open BetterBound

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (middle-of-three row)
  (define zero 0)
  (define one 1)
  (define two 2)
  (define bit 0)
  (define a 0)
  (define b 0)
  (define c 0)
  (define count 0)
  (define met 0)
  (define middle 0)
  (define (read cell)
    (set! bit (vector-ref row cell)))
  (define (meet)
    (set! met (+ met 1))
    (if (= met two)
        (set! middle count)))
  (define (climb)
    (if (= count a) (meet))
    (if (= count b) (meet))
    (if (= count c) (meet))
    (if (= met zero)
        (begin (set! count (+ count 1)) (climb))
        (if (= met one)
            (begin (set! count (+ count 1)) (climb)))))
  (read 0)
  (if (= bit one) (set! a (+ a 1)))
  (read 1)
  (if (= bit one) (set! a (+ a 2)))
  (read 2)
  (if (= bit one) (set! a (+ a 4)))
  (read 3)
  (if (= bit one) (set! b (+ b 1)))
  (read 4)
  (if (= bit one) (set! b (+ b 2)))
  (read 5)
  (if (= bit one) (set! b (+ b 4)))
  (read 6)
  (if (= bit one) (set! c (+ c 1)))
  (read 7)
  (if (= bit one) (set! c (+ c 2)))
  (read 8)
  (if (= bit one) (set! c (+ c 4)))
  (climb)
  middle)"

end BetterBound.Problems.MiddleOfThree
