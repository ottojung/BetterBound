import BetterBound.Data

/-!
# The task of `count-inversions`

The program takes a vector of whole numbers from 0 to 255. It returns how many pairs are the
wrong way round: the larger number stands before the smaller one. A list in order has none,
and the more there are, the more the list is out of order. This file uses only Lean's core
library.
-/

namespace BetterBound.Problems.CountInversions

def args (x : List Nat) : List Data := [.nums x]

/-- How many numbers of the list are smaller than `n`. -/
def smaller (n : Nat) (x : List Nat) : Nat := x.countP (· < n)

/-- The pairs that are the wrong way round: for each number, the smaller ones after it. -/
def inversions : List Nat → Nat
  | [] => 0
  | n :: x => smaller n x + inversions x

def Correct (x : List Nat) (d : Data) : Prop := d = .int (inversions x)

-- 5 stands before 2, before 4 and before 1, 2 before 1, and 4 before 1
example : inversions [5, 2, 4, 1] = 5 := rfl

end BetterBound.Problems.CountInversions
