import BetterBound.Data

/-!
# The task of `largest-number`

The program takes a vector of whole numbers from 0 to 255. It returns the largest one, or 0 if
the vector is empty. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.LargestNumber

def args (x : List Nat) : List Data := [.nums x]

/-- The largest number of the list, and 0 for an empty list. -/
def largest : List Nat → Nat
  | [] => 0
  | n :: x => max n (largest x)

def Correct (x : List Nat) (d : Data) : Prop := d = .int (largest x)

example : largest [7, 200, 31] = 200 := rfl

end BetterBound.Problems.LargestNumber
