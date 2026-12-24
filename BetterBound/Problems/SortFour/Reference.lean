import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Problems.SortFour.Task

/-!
# The reference program for `sort-four`

Bubble sort with six compare-and-swap steps: positions (0, 1), (1, 2), (2, 3),
then (0, 1), (1, 2), then (0, 1). Each step compares two neighbouring numbers by
their upper bits, and by their lower bits when the upper bits are equal, and
swaps them bit by bit if the first is larger. It never stops early. This file
uses only Lean's core library.

There are only 256 inputs, so the proof simply runs the program on every one of
them: the kernel checks that each run halts with the right answer, and adds up
the steps.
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

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-- Fuel enough for every run. -/
def fuel : Nat := 300

/-- The steps the reference program takes on input `x`. -/
def cost (x : Nat) : Nat := (run reference.code fuel (init x)).steps

/-- Whether the run on `x` halts with the right answer. -/
def good (x : Nat) : Bool :=
  (run reference.code fuel (init x)).status == .halted &&
    answerRow (run reference.code fuel (init x)) == some (row (sort (nums x)))

theorem good_all : ∀ x, x < 256 → good x = true := by decide +kernel

/-- The steps over all 256 inputs, added up. -/
theorem total_cost : ((List.range 256).map cost).sum = 35420 := by decide +kernel

/-- On every input below 256 the reference program halts with the right answer
after `cost x` steps. -/
theorem reference_spec (x : Nat) (hx : x < 256) :
    (run reference.code fuel (init x)).status = .halted ∧
      (run reference.code fuel (init x)).steps = cost x ∧
      Correct x (run reference.code fuel (init x)) := by
  have h := good_all x hx
  simp only [good, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, rfl, h.2⟩

end BetterBound.Problems.SortFour
