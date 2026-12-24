import BetterBound.Problems.Inputs

/-!
# The task of `best-trade`

A price goes up or down by 1 every day. The row says how: 1 for a day it goes up,
0 for a day it goes down. The program returns the most you could have gained by
buying once and selling once, on the same day or later, and 0 if every trade
loses. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.BestTrade

open BetterBound

/-- How much the price changes over some days. -/
def change : List Bool → Int
  | [] => 0
  | up :: days => (if up then 1 else -1) + change days

/-- Register 0 refers to the row. -/
def init (x : List Bool) : State := rowInit x

/-- A final state is correct if register 0 holds a gain that some trade makes and
no trade beats. A trade holds the days `b` between buying and selling, with the
days `a` before it and the days `c` after it. -/
def Correct (x : List Bool) (s : State) : Prop :=
  ∃ m : Nat, (∃ a b c, x = a ++ b ++ c ∧ change b = m) ∧
    (∀ a b c, x = a ++ b ++ c → change b ≤ m) ∧ s.regs 0 = .num (m : Int)

end BetterBound.Problems.BestTrade
