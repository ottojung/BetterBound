import BetterBound.SchemeSyntax
import BetterBound.Problems.DivisibleByThree.Task

/-!
# The reference program for `divisible-by-three`

It takes 3 away until the number is 0, 1 or 2, as a child counts. This file uses
only Lean's core library.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `n`, the input; 1 `zero`; 2 `one`; 3 `two`; 4 `answer`.
-/

namespace BetterBound.Problems.DivisibleByThree

open BetterBound BetterBound.Lang BetterBound.Scheme

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (divisible-by-three n)
  (define zero 0)
  (define one 1)
  (define two 2)
  (define answer 0)
  (define (count)
    (if (= n zero)
        (set! answer 1)
        (if (not (= n one))
            (if (not (= n two))
                (begin
                  (set! n (- n 3))
                  (count))))))
  (count)
  answer)"

/-- What `count` translates to. -/
def countBody : Stmt :=
  .ite (.eq 0 1) (.op (.const 4 1))
    (.ite (.ne 0 2)
      (.ite (.ne 0 3) (.seq (Stmt.rep 3 (.op (.dec 0))) .again) .skip) .skip)

theorem reference_main : reference.main =
    .seq (Stmt.block [.op (.const 1 0), .op (.const 2 1), .op (.const 3 2), .op (.const 4 0),
      .fix countBody]) (.op (.copy 0 4)) := by decide +kernel

/-- What holds at the top of `count` when `n` holds `v`. -/
structure AtLoop (v : Nat) (s : State) : Prop where
  status : s.status = .running
  r0 : s.regs 0 = .num (v : Int)
  r1 : s.regs 1 = .num 0
  r2 : s.regs 2 = .num 1
  r3 : s.regs 3 = .num 2
  r4 : s.regs 4 = .num 0

/-- The steps the last round of `count` takes when `n` holds 0, 1 or 2. -/
def lastCost (r : Nat) : Nat := if r = 0 then 2 else if r = 1 then 3 else 5

/-- One round of `count` when `n` holds 3 or more: take 3 away. -/
theorem round (v : Nat) {s : State} (h : AtLoop (v + 3) s) :
    ∃ u, BigK countBody s u true ∧ AtLoop v u ∧ u.steps = s.steps + 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h2' : s.regs 0 = .num ((v : Int) + 3) := by rw [h2]; push_cast; rfl
  refine ⟨_, BigK.ite_eq_false h2' h3 (by omega)
    (BigK.ite_ne_true (by simpa using h2') h4 (by omega)
      (BigK.ite_ne_true (by simpa using h2') h5 (by omega)
        (BigK.seq (Big.rep_succ (Big.op _ _ ?_) (Big.rep_succ (Big.op _ _ ?_)
          (Big.rep_succ (Big.op _ _ ?_) (Big.skip _)))) (BigK.again _ ?_)))), ?_, ?_⟩
  all_goals first
    | (constructor <;> simp [exec, State.next, setReg, h1, h2', h3, h4, h5, h6] <;> omega)
    | (simp [exec, State.next, setReg, h1, h2'] <;> omega)

theorem count_spec : ∀ q r s, r < 3 → AtLoop (3 * q + r) s →
    ∃ t, Big (.fix countBody) s t ∧ t.status = .running ∧
      t.regs 4 = .num (if r = 0 then 1 else 0) ∧ t.steps = s.steps + 7 * q + lastCost r := by
  intro q
  induction q with
  | zero =>
    intro r s hr h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp only [Nat.mul_zero, Nat.zero_add] at h2
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · refine ⟨_, Big.fix_done (Big.ite_eq_true h2 h3 (by simp)
        (Big.op _ _ (by simp [exec, State.next, h1]))), ?_, ?_, ?_⟩ <;>
        simp [exec, State.next, setReg, h1, lastCost]
    · refine ⟨_, Big.fix_done (Big.ite_eq_false h2 h3 (by simp)
        (Big.ite_ne_false (by simpa using h2) h4 (by simp) (Big.skip _))), ?_, ?_, ?_⟩ <;>
        simp [h1, h6, lastCost] <;> omega
    · refine ⟨_, Big.fix_done (Big.ite_eq_false h2 h3 (by simp)
        (Big.ite_ne_true (by simpa using h2) h4 (by simp)
          (Big.ite_ne_false (by simpa using h2) h5 (by simp) (Big.skip _)))), ?_, ?_, ?_⟩ <;>
        simp [h1, h6, lastCost] <;> omega
  | succ q ih =>
    intro r s hr h
    obtain ⟨u, hu, hua, hus⟩ := round (3 * q + r) (by rwa [show 3 * q + r + 3 = 3 * (q + 1) + r by omega])
    obtain ⟨t, ht, ht1, ht4, hts⟩ := ih r u hr hua
    refine ⟨t, Big.fix_again hu ht, ht1, ht4, ?_⟩
    rw [hts, hus]
    omega

/-- The reference program answers every number n in at most `7 n / 3 + 11`
steps: `3 · steps ≤ 7 n + 33`. -/
theorem reference_spec (n : Nat) :
    ∃ f, (run reference.code f (init n)).status = .halted ∧
      3 * (run reference.code f (init n)).steps ≤ 7 * n + 33 ∧
      Correct n (run reference.code f (init n)) := by
  let s4 := exec (Op.const 4 0).instr (exec (Op.const 3 2).instr (exec (Op.const 2 1).instr
    (exec (Op.const 1 0).instr (init n))))
  have hs : AtLoop (3 * (n / 3) + n % 3) s4 := by
    constructor <;> simp [s4, exec, init, numInit, State.init, numRegs, State.next, setReg] <;>
      omega
  have hst : s4.steps = 4 := by simp [s4, exec, init, numInit, State.init, State.next]
  obtain ⟨t, ht, ht1, ht4, hts⟩ := count_spec (n / 3) (n % 3) s4 (Nat.mod_lt _ (by omega)) hs
  have hb : Big reference.main (init n) (exec (Op.copy 0 4).instr t) := by
    rw [reference_main]
    refine Big.seq (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_)
      (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_)
        (Big.block_cons ht (Big.skip _)))))) (Big.op _ _ ?_)
    all_goals simp [exec, init, numInit, State.init, State.next, ht1]
  obtain ⟨f, hf, hfs, hfr, -, -⟩ := Program.run hb rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    have : (exec (Op.copy 0 4).instr t).steps = t.steps + 1 := by simp [exec, State.next]
    rw [this, hts, hst]
    unfold lastCost
    split <;> (try split) <;> omega
  · rw [Correct, answers_iff_of_decide, hfr]
    simp [exec, State.next, setReg, ht4]

end BetterBound.Problems.DivisibleByThree
