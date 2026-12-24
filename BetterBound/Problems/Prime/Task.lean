import BetterBound.Problems.Inputs

/-!
# The task of `prime`

The program takes a whole number n, 0 or more, and returns 1 if n is prime and
0 if it is not. This file uses only Lean's core library; the problem's file
shows that `IsPrime` is Mathlib's `Nat.Prime`.
-/

namespace BetterBound.Problems.Prime

open BetterBound

/-- `n` is prime: it is at least 2, and its only divisors are 1 and itself. -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- Input `n` is in register 0; every other register holds 0. -/
def init (n : Nat) : State := numInit n

/-- A final state is correct if register 0 holds 1 when `n` is prime, and 0
when it is not. -/
def Correct (n : Nat) (s : State) : Prop := answers (IsPrime n) s

example : ¬ IsPrime 1 := fun h => by have := h.1; omega
example : ¬ IsPrime 91 := fun h => by
  rcases h.2 7 ⟨13, rfl⟩ with h | h <;> omega

end BetterBound.Problems.Prime
