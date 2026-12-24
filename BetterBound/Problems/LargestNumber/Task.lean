import BetterBound.Problems.Rows

/-!
# The task of `largest-number`

The program takes a list of whole numbers from 0 to 255 and returns the largest
one, or 0 for an empty list. This file uses only Lean's core library.

The row holds the numbers one after another, 8 binary digits each, the lowest
first.
-/

namespace BetterBound.Problems.LargestNumber

open BetterBound

/-- Register 0 refers to the row of numbers. -/
def init (xs : List Nat) : State := rowInit (numbersRow 8 xs)

/-- The largest number of the list, and 0 for an empty list. -/
def largest : List Nat → Nat
  | [] => 0
  | n :: xs => max n (largest xs)

/-- A final state is correct if register 0 holds the largest number. -/
def Correct (xs : List Nat) (s : State) : Prop := s.regs 0 = .num (largest xs : Int)

example : largest [200, 3, 77] = 200 := rfl

end BetterBound.Problems.LargestNumber
