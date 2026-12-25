import BetterBound.EveryInput

/-!
# The task of `middle-of-three`

The program takes three numbers from 0 to 7 and returns the middle one: the one that
is second when they are put in order. This file uses only Lean's core library.

The three numbers sit in a row of 9 bits, three bits each, the lowest bit first. An
input is a number `x` below 512, whose 9 binary digits, least significant first, are
that row.
-/

namespace BetterBound.Problems.MiddleOfThree

open BetterBound

/-- The middle one of three numbers. -/
def middle (a b c : Nat) : Nat := max (min a b) (min (max a b) c)

/-- The middle one of the three numbers of input `x`. -/
def answer (x : Nat) : Nat := middle (x % 8) (x / 8 % 8) (x / 64)

/-- Register 0 refers to the row of the 9 binary digits of `x`. -/
def init (x : Nat) : State := rowInit (digits 9 x)

/-- A final state is correct if register 0 holds the middle number. -/
def Correct (x : Nat) (s : State) : Prop := s.regs 0 = .num (answer x)

/-- Every input, with its answer: the checker can run a program on all of them. -/
def listing : Listing where
  count := 512
  input x := .row (digits 9 x)
  answer x := .num (answer x)

example : middle 6 1 4 = 4 ∧ middle 1 4 6 = 4 ∧ middle 5 2 5 = 5 := by decide
example : digits 9 0b100001110 = digits 3 6 ++ digits 3 1 ++ digits 3 4 := by decide
example : answer 0b100001110 = 4 := by decide

end BetterBound.Problems.MiddleOfThree
