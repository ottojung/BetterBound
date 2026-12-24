import BetterBound.ExecTactic
import BetterBound.Problems.ThreeInARow.Task

/-!
# The reference program for `three-in-a-row`

It looks at all eight lines, one after another, and never stops early. This file
uses only Lean's core library.

There are only 512 boards, so the proof simply runs the program on every one of
them: the kernel checks that each run halts with the right answer, and adds up
the steps.
-/

namespace BetterBound.Problems.ThreeInARow

open BetterBound BetterBound.Scheme

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (three-in-a-row board)
  (define one 1)
  (define stone 0)
  (define won 0)
  (define (look a b c)
    (set! stone (vector-ref board a))
    (if (= stone one)
        (begin
          (set! stone (vector-ref board b))
          (if (= stone one)
              (begin
                (set! stone (vector-ref board c))
                (if (= stone one)
                    (set! won 1)))))))
  (look 0 1 2)
  (look 3 4 5)
  (look 6 7 8)
  (look 0 3 6)
  (look 1 4 7)
  (look 2 5 8)
  (look 0 4 8)
  (look 2 4 6)
  won)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-- Fuel enough for every run. -/
def fuel : Nat := 120

/-- The steps the reference program takes on input `x`. -/
def cost (x : Nat) : Nat := (run reference.code fuel (init x)).steps

/-- Whether the run on `x` halts with the right answer. -/
def good (x : Nat) : Bool :=
  (run reference.code fuel (init x)).status == .halted &&
    (run reference.code fuel (init x)).regs 0 == .num (if Won (board x) then 1 else 0)

theorem good_all : ∀ x, x < 512 → good x = true := by decide +kernel

/-- The steps over all 512 boards, added up. -/
theorem total_cost : ((List.range 512).map cost).sum = 33280 := by decide +kernel

/-- On every board the reference program halts with the right answer after
`cost x` steps. -/
theorem reference_spec (x : Nat) (hx : x < 512) :
    (run reference.code fuel (init x)).status = .halted ∧
      (run reference.code fuel (init x)).steps = cost x ∧
      Correct x (run reference.code fuel (init x)) := by
  have h := good_all x hx
  simp only [good, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, rfl, answers_iff_of_decide.mpr h.2⟩
end BetterBound.Problems.ThreeInARow
