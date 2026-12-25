import BetterBound.EveryInput

/-!
# The task of `sort-four`

The program takes four numbers from 0 to 3 and returns them in order, smallest
first. This file uses only Lean's core library.

The four numbers sit in a row of 8 bits, two bits each, the lower bit first:
cells 0 and 1 hold the first number, cells 2 and 3 the second, and so on. An
input is a number `x` below 256, whose 8 binary digits, least significant
first, are that row. The answer is a row in the same form.
-/

namespace BetterBound.Problems.SortFour

open BetterBound

/-- The four numbers of input `x`, first to last. -/
def nums (x : Nat) : List Nat := [x % 4, x / 4 % 4, x / 16 % 4, x / 64 % 4]

/-- Insert a number into a list that is in order. -/
def insert (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insert a bs

/-- A list in order, smallest first. -/
def sort : List Nat → List Nat
  | [] => []
  | a :: as => insert a (sort as)

/-- A list of numbers from 0 to 3 as a row, two bits each, the lower bit first. -/
def row (l : List Nat) : List Bool := l.flatMap fun a => digits 2 a

/-- Input `x`: register 0 refers to the row of its 8 binary digits. -/
def init (x : Nat) : State := rowInit (digits 8 x)

/-- A final state is correct if register 0 refers to a row holding the four
numbers in order, smallest first. -/
def Correct (x : Nat) (s : State) : Prop := answerRow s = some (row (sort (nums x)))

example : nums 0b00011011 = [3, 2, 1, 0] := rfl
example : row (sort (nums 0b00011011)) = digits 8 0b11100100 := by decide
example : sort [2, 0, 3, 0] = [0, 0, 2, 3] := rfl

/-- Every input, with its answer: the checker can run a program on all of them. -/
def listing : Listing where
  count := 256
  input x := .row (digits 8 x)
  answer x := .row (row (sort (nums x)))

end BetterBound.Problems.SortFour
