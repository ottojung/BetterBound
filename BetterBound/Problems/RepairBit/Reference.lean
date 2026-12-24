import BetterBound.ExecTactic
import BetterBound.Problems.RepairBit.Task

/-!
# The reference program for `repair-bit`

It counts the 1s of each group. The places of the groups that come out odd are
1, 2 and 4, and they add up to the place of the wrong bit. The program works in
the row it was given. This file uses only Lean's core library.

There are only 128 inputs, so the proof simply runs the program on every one of
them: the kernel checks that each run halts with the right answer, and adds up
the steps.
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

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-- Fuel enough for every run. -/
def fuel : Nat := 150

/-- The steps the reference program takes on input `x`. -/
def cost (x : Nat) : Nat := (run reference.code fuel (init x)).steps

/-- Whether the run on `x` halts with the right answer. -/
def good (x : Nat) : Bool :=
  (run reference.code fuel (init x)).status == .halted &&
    answerRow (run reference.code fuel (init x)) == some (sent x)

theorem good_all : ∀ x, x < 128 → good x = true := by decide +kernel

/-- The steps over all 128 inputs, added up. -/
theorem total_cost : ((List.range 128).map cost).sum = 10184 := by decide +kernel

/-- On every input below 128 the reference program halts with the right answer
after `cost x` steps. -/
theorem reference_spec (x : Nat) (hx : x < 128) :
    (run reference.code fuel (init x)).status = .halted ∧
      (run reference.code fuel (init x)).steps = cost x ∧
      Correct x (run reference.code fuel (init x)) := by
  have h := good_all x hx
  simp only [good, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, rfl, h.2⟩
end BetterBound.Problems.RepairBit
