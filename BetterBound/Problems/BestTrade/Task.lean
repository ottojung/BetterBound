import BetterBound.Data

/-!
# The task of `best-trade`

The program takes a vector of numbers that say how much a price changes each day, 1 or -1. It
returns the most you could have gained by buying once and selling once, later or on the same
day: the largest total change over some days in a row, which is 0 if every other trade loses.
This file uses only Lean's core library.
-/

namespace BetterBound.Problems.BestTrade

def args (x : List Int) : List Data := [.ints x]

/-- `m` is what some trade gains, and no trade gains more. A trade holds the days `b` between
buying and selling, with the days `a` before it and the days `c` after it. -/
def Best (x : List Int) (m : Int) : Prop :=
  (∃ a b c, x = a ++ b ++ c ∧ b.sum = m) ∧ ∀ a b c, x = a ++ b ++ c → b.sum ≤ m

def Correct (x : List Int) (d : Data) : Prop := ∃ m, d = .int m ∧ Best x m

end BetterBound.Problems.BestTrade
