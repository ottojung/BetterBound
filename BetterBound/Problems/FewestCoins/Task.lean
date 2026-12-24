import BetterBound.Problems.Inputs

/-!
# The task of `fewest-coins`

The program takes an amount of money in cents and returns the smallest number of
coins that add up to it, with coins of 1, 5, 10 and 25 cents and as many of each
as needed. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.FewestCoins

open BetterBound

/-- `m` coins can pay exactly `n` cents: `a` coins of 1 cent, `b` of 5, `c` of 10
and `d` of 25. -/
def Pays (m n : Nat) : Prop :=
  ∃ a b c d, a + 5 * b + 10 * c + 25 * d = n ∧ a + b + c + d = m

/-- Register 0 holds the amount in cents. -/
def init (n : Nat) : State := numInit n

/-- A final state is correct if register 0 holds a number of coins that can pay
the amount, and no smaller number can. -/
def Correct (n : Nat) (s : State) : Prop :=
  ∃ m : Nat, Pays m n ∧ (∀ k, Pays k n → m ≤ k) ∧ s.regs 0 = .num (m : Int)

end BetterBound.Problems.FewestCoins
