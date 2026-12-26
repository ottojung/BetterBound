import BetterBound.Data

/-!
# The task of `prime`

The program takes a whole number n, 0 or more. It returns `#t` if n is prime, and `#f` if not.
This file uses only Lean's core library; the problem's file shows that `IsPrime` is Mathlib's
`Nat.Prime`.
-/

namespace BetterBound.Problems.Prime

/-- `n` is prime: it is at least 2, and its only divisors are 1 and itself. -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

def args (n : Nat) : List Data := [.int n]

def Correct (n : Nat) (d : Data) : Prop := d.Says (IsPrime n)

example : ¬ IsPrime 1 := fun h => by have := h.1; omega
example : ¬ IsPrime 91 := fun h => by
  rcases h.2 7 ⟨13, rfl⟩ with h | h <;> omega

end BetterBound.Problems.Prime
