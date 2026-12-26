import BetterBound.Data

/-!
# The task of `look-up`

The program takes a whole number and a vector of whole numbers in order, the smallest first.
All numbers are from 0 to 1,023. It returns `#t` if the number is in the vector, and `#f` if
not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.LookUp

def args (n : Nat) (x : List Nat) : List Data := [.int n, .nums x]

def Correct (n : Nat) (x : List Nat) (d : Data) : Prop := d.Says (n ∈ x)

end BetterBound.Problems.LookUp
