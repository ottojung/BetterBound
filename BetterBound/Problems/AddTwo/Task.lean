import BetterBound.EveryInput

/-!
# The task of `add-two`

The program takes two numbers from 0 to 15 and returns their sum. This file uses
only Lean's core library.

The two numbers sit in a row of 8 bits, four bits each, the lowest bit first: cells
0 to 3 hold the first number and cells 4 to 7 the second. An input is a number `x`
below 256, whose 8 binary digits, least significant first, are that row.
-/

namespace BetterBound.Problems.AddTwo

open BetterBound

/-- The sum of the two numbers of input `x`. -/
def sum (x : Nat) : Nat := x % 16 + x / 16

/-- Register 0 refers to the row of the 8 binary digits of `x`. -/
def init (x : Nat) : State := rowInit (digits 8 x)

/-- A final state is correct if register 0 holds the sum. -/
def Correct (x : Nat) (s : State) : Prop := s.regs 0 = .num (sum x)

/-- Every input, with its answer: the checker can run a program on all of them. -/
def listing : Listing where
  count := 256
  input x := .row (digits 8 x)
  answer x := .num (sum x)

example : digits 8 0b00111010 = digits 4 10 ++ digits 4 3 := by decide
example : sum 0b00111010 = 10 + 3 := rfl

end BetterBound.Problems.AddTwo
