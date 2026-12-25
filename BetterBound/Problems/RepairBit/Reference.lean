import BetterBound.SchemeSyntax
import BetterBound.Problems.RepairBit.Task

/-!
# The reference program for `repair-bit`

It counts the 1s of each group. The places of the groups that come out odd are
1, 2 and 4, and they add up to the place of the wrong bit. The program works in
the row it was given. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.RepairBit

open BetterBound BetterBound.Scheme

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (repair-bit row)
  (define zero 0)
  (define one 1)
  (define wrong 0)
  (define odd 0)
  (define bit 0)
  ; turn odd over if there is a 1 in this cell
  (define (count cell)
    (set! bit (vector-ref row cell))
    (if (= bit one)
        (if (= odd one)
            (set! odd 0)
            (set! odd 1))))
  ; cells are numbered from 0, so place 1 is cell 0
  (count 0)
  (count 2)
  (count 4)
  (count 6)
  (if (= odd one)
      (set! wrong (+ wrong 1)))
  (set! odd 0)
  (count 1)
  (count 2)
  (count 5)
  (count 6)
  (if (= odd one)
      (set! wrong (+ wrong 2)))
  (set! odd 0)
  (count 3)
  (count 4)
  (count 5)
  (count 6)
  (if (= odd one)
      (set! wrong (+ wrong 4)))
  (if (not (= wrong zero))
      (begin
        (set! wrong (- wrong 1))
        (set! bit (vector-ref row wrong))
        (if (= bit one)
            (vector-set! row wrong zero)
            (vector-set! row wrong one))))
  row)"

end BetterBound.Problems.RepairBit
