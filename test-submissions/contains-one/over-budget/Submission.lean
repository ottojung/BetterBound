import BetterBound.Problems.ContainsOne

/-!
A faster program for `contains-one`: turn the whole string into a number in one
priced conversion and compare it with 0. A string of length n costs
`(1 + 2n) + 4 = 2n + 5` steps, so the score is at most `2·1 + 5 = 7`.
-/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

def program : Program := [
  .toNum 1 0,      -- 0: r1 := the number the string spells, 1 + 2n steps
  .const 2 0,      -- 1: r2 := 0
  .jeq 1 2 5,      -- 2: the number is 0 exactly when there is no 1
  .const 0 1,      -- 3
  .halt,           -- 4
  .const 0 0,      -- 5
  .halt            -- 6
]

theorem ofBits_eq_zero (x : List Bool) : ofBits x = 0 ↔ true ∉ x := by
  induction x with
  | nil => simp [ofBits]
  | cons b bs ih => cases b <;> simp [ofBits, ih]

theorem spec (x : List Bool) :
    ∃ f, (run program f (init x)).status = .halted ∧
      (run program f (init x)).steps ≤ 2 * x.length + 5 ∧
      Correct x (run program f (init x)) := by
  refine ⟨5, ?_⟩
  by_cases h : ofBits x = 0
  · have hx : true ∉ x := (ofBits_eq_zero x).mp h
    simp [run, step, program, exec, init, State.init, initRegs, State.cells?, State.next,
      setReg, h, Correct, answer, hx]
    omega
  · have hx : true ∈ x := by
      by_contra hn; exact h ((ofBits_eq_zero x).mpr hn)
    simp [run, step, program, exec, init, State.init, initRegs, State.cells?, State.next,
      setReg, h, Correct, answer, hx]
    omega

theorem certificate : Certified problem program 7 1 :=
  certify_of_linear program 2 5 (by decide) spec

end BetterBoundSubmission
