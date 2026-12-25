import BetterBound.EveryInput

/-!
# The task of `count-ones`

The program takes 8 bits and returns how many of them are 1. This file uses only
Lean's core library.
-/

namespace BetterBound.Problems.CountOnes

open BetterBound

/-- Input `x`, from 0 to 255, is a row: its 8 binary digits, the lowest first. -/
def bits (x : Nat) : List Bool := digits 8 x

/-- How many bits of a row are 1. -/
def ones (row : List Bool) : Nat := row.count true

/-- Register 0 refers to the row. -/
def init (x : Nat) : State := rowInit (bits x)

/-- A final state is correct if register 0 holds the number of 1s. -/
def Correct (x : Nat) (s : State) : Prop := s.regs 0 = .num (ones (bits x))

/-- Every input, with its answer: the checker can run a program on all of them. -/
def listing : Listing where
  count := 256
  input x := .row (bits x)
  answer x := .num (ones (bits x))

example : ones [true, false, true, true, false, false, false, false] = 3 := by decide

end BetterBound.Problems.CountOnes
