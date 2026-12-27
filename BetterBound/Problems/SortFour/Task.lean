import BetterBound.Library.Sorted

/-!
# The task of `sort-four`

The program takes a vector of four whole numbers, 0 or more, and returns a vector of the same
numbers from the smallest to the largest. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.SortFour

def args (a b c d : Nat) : List Data := [.nums [a, b, c, d]]

def Correct (a b c d : Nat) (e : Data) : Prop := e.Sorts [a, b, c, d]

end BetterBound.Problems.SortFour
