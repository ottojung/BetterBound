import BetterBound.Machine

/-!
# How problems put their inputs in the machine and read the answer

Shared by the problems of the catalog. It uses only Lean's core library.

* A number input is in register 0 as a number. Every other register holds 0,
  and there are no vectors (`numInit`).
* A row input is a vector of bits, referred to by register 0. Every other
  register holds 0 (`rowInit`).
* A yes-or-no answer is the number 1 or 0 in register 0 (`answers`).
* A row answer is a vector referred to by register 0 (`answerRow`).
-/

namespace BetterBound.Problems

open BetterBound

/-- Register 0 holds the number `n`; every other register holds 0. -/
def numRegs (n : Nat) : Reg → Val := fun r => if r = 0 then .num (n : Int) else .num 0

/-- The machine state at the start of a run on the number `n`. -/
def numInit (n : Nat) : State := State.init (numRegs n) []

/-- Register 0 refers to vector 0; every other register holds 0. -/
def rowRegs : Reg → Val := fun r => if r = 0 then .vec 0 else .num 0

/-- The machine state at the start of a run on the row of bits `x`. -/
def rowInit (x : List Bool) : State := State.init rowRegs [x]

/-- A final state answers the question `q` correctly: register 0 holds 1 if `q`
holds, and 0 if it does not. -/
def answers (q : Prop) (s : State) : Prop :=
  (q ∧ s.regs 0 = .num 1) ∨ (¬ q ∧ s.regs 0 = .num 0)

theorem answers_of_true {q : Prop} {s : State} (h : q) (h1 : s.regs 0 = .num 1) :
    answers q s := Or.inl ⟨h, h1⟩

theorem answers_of_false {q : Prop} {s : State} (h : ¬ q) (h0 : s.regs 0 = .num 0) :
    answers q s := Or.inr ⟨h, h0⟩

theorem answers_iff_of_decide {q : Prop} [Decidable q] {s : State} :
    answers q s ↔ s.regs 0 = .num (if q then 1 else 0) := by
  unfold answers
  by_cases h : q <;> simp [h]

/-- The row of bits that register 0 refers to when the run ends, if it refers
to one. -/
def answerRow (s : State) : Option (List Bool) :=
  match s.regs 0 with
  | .vec id => s.heap[id]?
  | .num _ => none

/-- `n` written with exactly `w` binary digits, least significant first. -/
def digits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, n => (n % 2 = 1) :: digits w (n / 2)

theorem length_digits (w n : Nat) : (digits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [digits, ih]

end BetterBound.Problems
