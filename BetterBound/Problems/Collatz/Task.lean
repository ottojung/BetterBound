import BetterBound.SchemeSyntax

/-!
# The task of `collatz`

Start from a whole number n of at least 1. If it is even, halve it; if it is odd,
replace it with 3n + 1. The task is to say whether this reaches 1. The Collatz
conjecture says that it always does, and nobody has proved that. So no program is
known to be correct: a program that is proved to answer correctly for every
number settles which numbers reach 1. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Collatz

open BetterBound BetterBound.Lang BetterBound.Scheme

/-- One step of the sequence. -/
def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The number after `k` steps from `n`. -/
def after : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => after k (step n)

/-- `n` reaches 1 after some number of steps. -/
def Reaches (n : Nat) : Prop := ∃ k, after k n = 1

example : Reaches 6 := ⟨8, by decide⟩

/-- The Collatz conjecture: every number of at least 1 reaches 1. -/
def Conjecture : Prop := ∀ n, 1 ≤ n → Reaches n

/-- Input `x` stands for the number `x + 1`, which register 0 holds; every other
register holds 0, and there are no vectors. -/
def initRegs (x : Nat) : Reg → Val := fun r => if r = 0 then .num ((x + 1 : Nat) : Int) else .num 0

/-- The machine state at the start of a run on input `x`. -/
def init (x : Nat) : State := State.init (initRegs x) []

/-- A final state is correct if register 0 holds 1 when `x + 1` reaches 1, and 0
when it never does. -/
def Correct (x : Nat) (s : State) : Prop :=
  (Reaches (x + 1) ∧ s.regs 0 = .num 1) ∨ (¬ Reaches (x + 1) ∧ s.regs 0 = .num 0)

/-! ## Why nobody has a program yet

The shortest candidate answers 1 at once. It is correct on every input exactly
when the conjecture holds, so certifying it is proving the conjecture. -/

/-- Answer 1 without looking at the number. -/
def alwaysOne : Scheme.Program := scheme! "
(define (collatz n)
  (define answer 1)
  answer)"

theorem alwaysOne_main : alwaysOne.main = .seq (.op (.const 1 1)) (.op (.copy 0 1)) := by
  decide +kernel

/-- `alwaysOne` halts after 3 steps with 1 in register 0. -/
theorem alwaysOne_run (x : Nat) :
    ∃ f, (run alwaysOne.code f (init x)).status = .halted ∧
      (run alwaysOne.code f (init x)).steps = 3 ∧
      (run alwaysOne.code f (init x)).regs 0 = .num 1 := by
  have h : Big alwaysOne.main (init x)
      (exec (Op.copy 0 1).instr (exec (Op.const 1 1).instr (init x))) := by
    rw [alwaysOne_main]
    exact Big.seq (Big.op _ _ (by simp [exec, State.next, init, State.init]))
      (Big.op _ _ (by simp [exec, State.next, init, State.init]))
  obtain ⟨f, hf, hfs, hfr, -, -⟩ := Program.run h rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]; simp [exec, State.next, init, State.init]
  · rw [hfr]; simp [exec, State.next, init, State.init, setReg]

/-- `alwaysOne`'s answer is correct on input `x` exactly when `x + 1` reaches 1. -/
theorem alwaysOne_correct_iff (x : Nat) (s : State) (h : s.regs 0 = .num 1) :
    Correct x s ↔ Reaches (x + 1) := by
  constructor
  · rintro (⟨hr, -⟩ | ⟨-, h0⟩)
    · exact hr
    · rw [h] at h0; cases h0
  · intro hr; exact Or.inl ⟨hr, h⟩

end BetterBound.Problems.Collatz
