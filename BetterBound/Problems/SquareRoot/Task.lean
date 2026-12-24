import BetterBound.Problems.Inputs

/-!
# The task of `square-root`

The program takes a whole number n and returns the largest whole number r with
r · r at most n. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.SquareRoot

open BetterBound

/-- Register 0 holds the number n. -/
def init (n : Nat) : State := numInit n

/-- A final state is correct if register 0 holds a number whose square is at most
n, while the square of the next number is more than n. -/
def Correct (n : Nat) (s : State) : Prop :=
  ∃ r : Nat, r * r ≤ n ∧ n < (r + 1) * (r + 1) ∧ s.regs 0 = .num (r : Int)

end BetterBound.Problems.SquareRoot
