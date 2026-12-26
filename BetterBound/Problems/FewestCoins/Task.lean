import BetterBound.Data

/-!
# The task of `fewest-coins`

The program takes an amount of money in cents and returns the smallest number of coins that
add up to it, with coins of 1, 5, 10 and 25 cents and as many of each as needed. This file
uses only Lean's core library.
-/

namespace BetterBound.Problems.FewestCoins

/-- `m` coins can pay exactly `n` cents: `a` coins of 1 cent, `b` of 5, `c` of 10 and `d` of
25. -/
def Pays (m n : Nat) : Prop :=
  ∃ a b c d, a + 5 * b + 10 * c + 25 * d = n ∧ a + b + c + d = m

def args (n : Nat) : List Data := [.int n]

/-- The answer is a number of coins that can pay the amount, and no smaller number can. -/
def Correct (n : Nat) (d : Data) : Prop :=
  ∃ m : Nat, d = .int m ∧ Pays m n ∧ ∀ k, Pays k n → m ≤ k

-- 30 cents are a coin of 25 and one of 5
example : Pays 2 30 := ⟨0, 1, 0, 1, rfl, rfl⟩

end BetterBound.Problems.FewestCoins
