import BetterBound.Data

/-!
# The task of `divisible-by-three`

The program takes a whole number n, 0 or more. It returns `#t` if 3 divides n, and `#f` if
not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.DivisibleByThree

def args (n : Nat) : List Data := [.int n]

def Correct (n : Nat) (d : Data) : Prop := d.Says (3 ∣ n)

end BetterBound.Problems.DivisibleByThree
