import BetterBound.Encoding
import BetterBound.Problems.Prime.Count

set_option linter.unusedSimpArgs false

/-!
# The reference program for `prime`

Trial division, done by counting. If n is 0 or 1 the answer is 0. Otherwise it
tries every d from 2 up to n - 1, and stops at the first d that divides n, with
the answer 0; if none does, the answer is 1. To test whether d divides n, it
counts n down to 0 one at a time, with a second counter that counts down from d
and starts again at d whenever it reaches 0: d divides n exactly when that
counter is back at d at the end. Its work grows with n squared: about `6 n²`
steps for a prime n. This file uses only Lean's core library.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `n`, the input; 1 `d`; 2 `left`; 3 `count`; 4 `zero`;
5 `one`; 6 `answer`. The two procedures, and their proofs, are in `Count.lean`.
-/

namespace BetterBound.Problems.Prime

open BetterBound BetterBound.Lang BetterBound.Scheme

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (prime n)
  (define d 2)
  (define left 0)
  (define count 0)
  (define zero 0)
  (define one 1)
  (define answer 0)
  ; count left down to 0, and count down from d alongside, starting again at d
  ; whenever it reaches 0: count is back at d exactly when d divides left
  (define (count-down)
    (if (not (= left zero))
        (begin
          (set! left (- left 1))
          (set! count (- count 1))
          (if (= count zero)
              (set! count d))
          (count-down))))
  ; try d, d + 1, ... up to n - 1, and stop at the first that divides n
  (define (try-divisors)
    (if (= d n)
        (set! answer 1)
        (begin
          (set! left n)
          (set! count d)
          (count-down)
          (if (not (= count d))
              (begin
                (set! d (+ d 1))
                (try-divisors))))))
  (if (not (= n zero))
      (if (not (= n one))
          (try-divisors)))
  answer)"

/-- The program's six definitions. -/
def defs : List Stmt := [.op (.const 1 2), .op (.const 2 0), .op (.const 3 0), .op (.const 4 0),
  .op (.const 5 1), .op (.const 6 0)]

/-- The body: try the divisors unless `n` is 0 or 1. -/
def body : Stmt := .ite (.ne 0 4) (.ite (.ne 0 5) (tryDivisors 0 1 2 3 4 6) .skip) .skip

theorem reference_main : reference.main = .seq (Stmt.block (defs ++ [body])) (.op (.copy 0 6)) := by
  decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 1024 := by decide +kernel

/-- The state after the definitions. -/
def afterDefs (n : Nat) : State :=
  exec (Op.const 6 0).instr (exec (Op.const 5 1).instr (exec (Op.const 4 0).instr
    (exec (Op.const 3 0).instr (exec (Op.const 2 0).instr (exec (Op.const 1 2).instr
      (init n))))))

/-- What the registers hold after the definitions. -/
theorem afterDefs_regs (n r : Nat) : (afterDefs n).regs r =
    if r = 1 then .num 2 else if r = 5 then .num 1 else if r = 0 then .num (n : Int)
    else .num 0 := by
  by_cases h1 : r = 1
  · subst h1; simp [afterDefs, exec, State.next, init, numInit, State.init, numRegs, setReg]
  by_cases h5 : r = 5
  · subst h5; simp [afterDefs, exec, State.next, init, numInit, State.init, numRegs, setReg]
  by_cases h0 : r = 0
  · subst h0; simp [afterDefs, exec, State.next, init, numInit, State.init, numRegs, setReg]
  simp [afterDefs, exec, State.next, init, numInit, State.init, numRegs, setReg, h0, h1, h5]

@[simp] theorem afterDefs_status (n : Nat) : (afterDefs n).status = .running := by
  simp [afterDefs, exec, State.next, init, numInit, State.init]

@[simp] theorem afterDefs_steps (n : Nat) : (afterDefs n).steps = 6 := by
  simp [afterDefs, exec, State.next, init, numInit, State.init]

theorem defs_run (n : Nat) : Big (Stmt.block defs) (init n) (afterDefs n) := by
  simp only [defs, afterDefs]
  repeat' first
    | exact Big.skip _
    | (apply Big.op; simp [Op.instr, exec, State.next, init, numInit, State.init])
    | apply Big.block_cons

/-- The body on `n`: the answer register ends up saying whether `n` is prime, and
the run so far takes at most `6 n² + 12` steps. -/
theorem body_run (n : Nat) :
    ∃ t, Big body (afterDefs n) t ∧ t.status = .running ∧ Says (IsPrime n) (t.regs 6) ∧
      t.steps ≤ 6 * n * n + 12 := by
  by_cases h0 : n = 0
  · subst h0
    refine ⟨_, Big.ite_ne_false (m := 0) (n := 0) (by simp [afterDefs_regs]) (by simp [afterDefs_regs]) rfl
      (Big.skip _), by simp [afterDefs_regs], ?_, by simp [afterDefs_regs]⟩
    right; exact ⟨fun h => by have := h.1; omega, by simp [afterDefs_regs]⟩
  by_cases h1 : n = 1
  · subst h1
    refine ⟨_, Big.ite_ne_true (m := 1) (n := 0) (by simp [afterDefs_regs]) (by simp [afterDefs_regs])
      (by omega) (Big.ite_ne_false (m := 1) (n := 1) (by simp [afterDefs_regs]) (by simp [afterDefs_regs])
        rfl (Big.skip _)), by simp [afterDefs_regs], ?_, by simp [afterDefs_regs]⟩
    right; exact ⟨fun h => by have := h.1; omega, by simp [afterDefs_regs]⟩
  obtain ⟨t, ht, hts, -, hta, -, htt⟩ := tryDivisors_spec (n := 0) (d := 1) (left := 2) (count := 3)
    (zero := 4) (ans := 6) ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩ n (n - 2) 2 (tick (tick (afterDefs n) 1) 1) (by omega) (by omega)
    (fun e h1 h2 => by omega) (by simp [afterDefs_regs]) (by simp [afterDefs_regs]) (by simp [afterDefs_regs])
    (by simp [afterDefs_regs]) (by simp [afterDefs_regs])
  refine ⟨_, Big.ite_ne_true (m := n) (n := 0) (by simp [afterDefs_regs]) (by simp [afterDefs_regs])
    (by omega) (Big.ite_ne_true (m := n) (n := 1) (by simp [afterDefs_regs]) (by simp [afterDefs_regs])
      (by omega) ht), by simpa using hts, by simpa using hta, ?_⟩
  simp only [tick_steps, afterDefs_steps] at htt ⊢
  have : (n - 2) * (6 * n + 7) + 2 * (6 * n + 7) = 6 * n * n + 7 * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_add, Nat.mul_comm n (6 * n),
      Nat.mul_comm n 7]
  omega

/-- The reference program answers every number n in at most `6 n² + 14` steps. -/
theorem reference_spec (n : Nat) :
    ∃ f, (run reference.code f (init n)).status = .halted ∧
      (run reference.code f (init n)).steps ≤ 6 * n * n + 0 * n + 14 ∧
      Correct n (run reference.code f (init n)) := by
  obtain ⟨t, ht, hts, hta, htt⟩ := body_run n
  have hb : Big reference.main (init n) (exec (Op.copy 0 6).instr t) := by
    rw [reference_main]
    exact Big.seq (Big.block_append (defs_run n) (Big.block_cons ht (Big.skip _)))
      (Big.op _ _ (by simp [exec, State.next, hts]))
  obtain ⟨f, hf, hfs, hfr, -, -⟩ := Program.run hb rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    have : (exec (Op.copy 0 6).instr t).steps = t.steps + 1 := by simp [exec, State.next]
    rw [this]
    omega
  · have hr : (exec (Op.copy 0 6).instr t).regs 0 = t.regs 6 := by simp [exec, State.next, setReg]
    unfold Correct answers
    rw [hfr, hr]
    exact hta

end BetterBound.Problems.Prime
