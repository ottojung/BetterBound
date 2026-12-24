import BetterBound.Problems.Rows

/-!
# The task of `count-inversions`

The program takes a list of whole numbers from 0 to 255 and returns how many
pairs are the wrong way round: the larger number stands before the smaller one. A
list in order has none, and the more there are, the more the list is out of
order. This file uses only Lean's core library.

The row holds the numbers one after another, 8 binary digits each, the lowest
first.
-/

namespace BetterBound.Problems.CountInversions

open BetterBound

/-- Register 0 refers to the row of numbers. -/
def init (xs : List Nat) : State := rowInit (numbersRow 8 xs)

/-- How many numbers of the list are smaller than `n`. -/
def smaller (n : Nat) (xs : List Nat) : Nat := xs.countP fun m => decide (m < n)

/-- The pairs that are the wrong way round: for each number, the smaller ones
after it. -/
def inversions : List Nat → Nat
  | [] => 0
  | n :: xs => smaller n xs + inversions xs

/-- A final state is correct if register 0 holds the number of such pairs. -/
def Correct (xs : List Nat) (s : State) : Prop := s.regs 0 = .num (inversions xs : Int)

-- 5 stands before 2, before 4 and before 1, 2 before 1, and 4 before 1
example : inversions [5, 2, 4, 1] = 5 := rfl

end BetterBound.Problems.CountInversions
