import BetterBound.Problems.Sorted

/-!
# The task of `sort-bits`

The program takes a vector of the numbers 0 and 1, and returns a vector of the same numbers in
order: all the 0s, then all the 1s. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.SortBits

def args (x : List Nat) : List Data := [.nums x]

def Correct (x : List Nat) (d : Data) : Prop := d.Sorts x

end BetterBound.Problems.SortBits
