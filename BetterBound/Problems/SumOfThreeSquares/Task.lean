import BetterBound.Problems.Inputs

/-!
# The task of `sum-of-three-squares`

The program takes a whole number n and returns 1 if n is the sum of three square
numbers, and 0 if it is not. Zero counts as a square, so 5 = 4 + 1 + 0 is such a
sum, and 7 is not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.SumOfThreeSquares

open BetterBound

/-- `n` is the sum of three squares. -/
def Sum (n : Nat) : Prop := ∃ a b c, a * a + b * b + c * c = n

/-- Register 0 holds the number n. -/
def init (n : Nat) : State := numInit n

/-- A final state is correct if register 0 holds 1 when n is the sum of three
squares, and 0 when it is not. -/
def Correct (n : Nat) (s : State) : Prop := answers (Sum n) s

example : Sum 14 := ⟨1, 2, 3, rfl⟩

end BetterBound.Problems.SumOfThreeSquares
