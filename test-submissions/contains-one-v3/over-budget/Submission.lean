import BetterBound.Problems.ContainsOne

/-!
Rejected: this is the `tonum` test submission, checked with a budget of 10
thousand heartbeats, too small for its proofs.

A faster program for `contains-one-v2`: turn the whole string into a number in
one priced conversion, and the answer is 1 unless that number is 0. A string of
length n costs at most `(1 + 2n) + 3 + 1 + 1 = 2n + 6` steps, so the score is at
most `2·1 + 6 = 8`.
-/

open BetterBound BetterBound.Lang BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

scheme_variables bits number answer

def program : Scheme := [scheme|
  (define (containsOne bits)
    (set! number (vector->number bits))
    (when (not (= number answer))
      (set! answer 1))
    answer) ]

theorem ofBits_eq_zero (x : List Bool) : ofBits x = 0 ↔ true ∉ x := by
  induction x with
  | nil => simp [ofBits]
  | cons b bs ih => cases b <;> simp [ofBits, ← ih] <;> omega

theorem spec (x : List Bool) :
    ∃ f, (run program.code f (init x)).status = .halted ∧
      (run program.code f (init x)).steps ≤ 2 * x.length + 6 ∧
      Correct x (run program.code f (init x)) := by
  refine ⟨6, ?_⟩
  by_cases h : ofBits x = 0
  · have hx : true ∉ x := (ofBits_eq_zero x).mp h
    simp [Scheme.code, Scheme.main, program, Lang.program, Stmt.compile, Stmt.block,
      Stmt.size, run, step, exec, init, State.init, initRegs, State.cells?, State.next,
      setReg, h, Correct, answer, hx] <;> omega
  · have hx : true ∈ x :=
      Classical.byContradiction fun hn => h ((ofBits_eq_zero x).mpr hn)
    simp [Scheme.code, Scheme.main, program, Lang.program, Stmt.compile, Stmt.block,
      Stmt.size, run, step, exec, init, State.init, initRegs, State.cells?, State.next,
      setReg, h, Correct, answer, hx] <;> omega

theorem certificate : Certified problem program 8 1 :=
  certify_of_linear program 2 6 (by decide) spec

end BetterBoundSubmission
