import BetterBound.Problems.Rows

/-!
# The task of `look-up`

The program takes a number and a list of numbers that is already in order,
smallest first, and returns 1 if the number is in the list, and 0 if not. All
numbers are from 0 to 1,023. This file uses only Lean's core library.

The row holds the number to look for, then the list, 10 binary digits for each
number, the lowest first.
-/

namespace BetterBound.Problems.LookUp

open BetterBound

/-- The numbers of `xs` in order, smallest first. -/
def ordered (xs : List Nat) : List Nat := xs.mergeSort fun a b => decide (a ≤ b)

/-- Input `(n, xs)` asks for `n` in the list that holds the numbers of `xs` in
order. Register 0 refers to the row of `n` and that list. -/
def init (n : Nat) (xs : List Nat) : State := rowInit (numbersRow 10 (n :: ordered xs))

/-- A final state is correct if register 0 holds 1 when `n` is in the list, and 0
when it is not. -/
def Correct (n : Nat) (xs : List Nat) (s : State) : Prop := answers (n ∈ ordered xs) s

end BetterBound.Problems.LookUp
