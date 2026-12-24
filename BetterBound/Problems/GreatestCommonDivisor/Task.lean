import BetterBound.Problems.Inputs

/-!
# The task of `greatest-common-divisor`

The program takes two whole numbers from 0 to 65,535 and returns the largest
number that divides both. If one of them is 0, that is the other one. This file
uses only Lean's core library.

The row holds the two numbers, 16 binary digits each, the lowest first.
-/

namespace BetterBound.Problems.GreatestCommonDivisor

open BetterBound

/-- Register 0 refers to the digits of `a`, then those of `b`. -/
def init (a b : Nat) : State := rowInit (digits 16 a ++ digits 16 b)

/-- A final state is correct if register 0 holds a number that divides both `a`
and `b`, and that every other such number divides. -/
def Correct (a b : Nat) (s : State) : Prop :=
  ∃ g : Nat, g ∣ a ∧ g ∣ b ∧ (∀ d, d ∣ a → d ∣ b → d ∣ g) ∧ s.regs 0 = .num (g : Int)

end BetterBound.Problems.GreatestCommonDivisor
