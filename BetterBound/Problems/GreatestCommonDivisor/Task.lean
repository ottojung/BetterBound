import BetterBound.Data

/-!
# The task of `greatest-common-divisor`

The program takes two whole numbers a and b from 0 to 65,535 and returns the largest number that
divides both. If one of them is 0, that is the other one. This file uses only Lean's core
library.
-/

namespace BetterBound.Problems.GreatestCommonDivisor

def args (a b : Nat) : List Data := [.int a, .int b]

/-- The answer divides both `a` and `b`, and every other number that does divides it. -/
def Correct (a b : Nat) (d : Data) : Prop :=
  ∃ g : Nat, d = .int g ∧ g ∣ a ∧ g ∣ b ∧ ∀ e, e ∣ a → e ∣ b → e ∣ g

end BetterBound.Problems.GreatestCommonDivisor
