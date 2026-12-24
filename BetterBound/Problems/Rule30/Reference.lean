import BetterBound.ExecTactic
import BetterBound.Problems.Rule30.Task

/-!
# The reference program for `rule-30`

It makes a row of 2n + 3 cells, wide enough that nothing black reaches its ends,
and plays all n steps on the whole row. A step goes along the row from the left
and remembers the old colour of the cell it has just changed. This file uses only
Lean's core library.
-/

namespace BetterBound.Problems.Rule30

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (rule-30 n)
  (define zero 0)
  (define one 1)
  (define width 3)
  (define k 0)
  (define cells 0)
  (define last 0)
  (define pos 0)
  (define left 0)
  (define here 0)
  (define right 0)
  ; width := 2 n + 3
  (define (measure)
    (if (not (= k n))
        (begin
          (set! k (+ k 1))
          (set! width (+ width 2))
          (measure))))
  ; one step: here holds the old colour of the cell at pos, left the old colour
  ; of the one before it
  (define (sweep)
    (if (not (= pos last))
        (begin
          (set! right (+ pos 1))
          (set! right (vector-ref cells right))
          (if (= here one)
              (if (= left one)
                  (vector-set! cells pos zero)
                  (vector-set! cells pos one))
              (if (= left right)
                  (vector-set! cells pos zero)
                  (vector-set! cells pos one)))
          (set! left here)
          (set! here right)
          (set! pos (+ pos 1))
          (sweep))))
  (define (play)
    (if (not (= k zero))
        (begin
          (set! k (- k 1))
          (set! left 0)
          (set! pos 1)
          (set! here (vector-ref cells pos))
          (sweep)
          (play))))
  (measure)
  (set! cells (make-vector width 0))
  (set! last (- width 1))
  (set! pos (+ n 1))
  (vector-set! cells pos one)
  (play)
  (set! pos (+ n 1))
  (set! here (vector-ref cells pos))
  here)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference
def go (n) := let s := run reference.code 1000000 (init n); (repr s.status, repr (s.regs 0), s.steps)
#eval (List.range 12).map go
end BetterBound.Problems.Rule30
