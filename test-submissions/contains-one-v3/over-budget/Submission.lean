import BetterBound.Problems.ContainsOne

/-!
Rejected: this is the `tonum` test submission, checked with a budget of 10
thousand heartbeats, too small for its proofs.

A faster program for `contains-one-v3`: turn the whole string into a number in
one priced conversion, and the answer is 1 unless that number is 0. A string of
length n costs at most `(1 + 2n) + 1 + 3 + 1 + 1 = 2n + 7` steps, so the score
is at most `2·1 + 7 = 9`.
-/

open BetterBound BetterBound.Scheme BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

def program : Scheme.Program := scheme! "
(define (contains-one bits)
  (define number (vector->number bits))
  (define answer 0)
  (if (not (= number answer))
      (set! answer 1))
  answer)"

/-- The machine code the program translates to. -/
theorem code_eq : program.code =
    [.toNum 1 0, .const 2 0, .jeq 1 2 5, .const 2 1, .jmp 5, .copy 0 2, .halt] := by
  decide +kernel

theorem ofBits_eq_zero (x : List Bool) : ofBits x = 0 ↔ true ∉ x := by
  induction x with
  | nil => simp [ofBits]
  | cons b bs ih => cases b <;> simp [ofBits, ← ih] <;> omega

theorem spec (x : List Bool) :
    ∃ f, (run program.code f (init x)).status = .halted ∧
      (run program.code f (init x)).steps ≤ 2 * x.length + 7 ∧
      Correct x (run program.code f (init x)) := by
  refine ⟨7, ?_⟩
  rw [code_eq]
  by_cases h : ofBits x = 0
  · have hx : true ∉ x := (ofBits_eq_zero x).mp h
    simp [run, step, exec, init, State.init, initRegs, State.cells?, State.next,
      setReg, h, Correct, answer, hx] <;> omega
  · have hx : true ∈ x :=
      Classical.byContradiction fun hn => h ((ofBits_eq_zero x).mpr hn)
    simp [run, step, exec, init, State.init, initRegs, State.cells?, State.next,
      setReg, h, Correct, answer, hx] <;> omega

theorem certificate : Certified problem program 9 1 :=
  certify_of_linear program 2 7 (by decide +kernel) (by decide +kernel) spec

end BetterBoundSubmission
