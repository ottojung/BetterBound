import BetterBound.Problems.Sorted

/-!
# The task of `sort-bytes`

The program takes a vector of whole numbers from 0 to 255, and returns a vector of the same
numbers from the smallest to the largest. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.SortBytes

def args (x : List Nat) : List Data := [.nums x]

def Correct (x : List Nat) (d : Data) : Prop := d.Sorts x

end BetterBound.Problems.SortBytes
