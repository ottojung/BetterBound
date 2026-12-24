import BetterBound.Problems.Inputs

/-!
# The task of `palindrome`

The program takes a row of bits and returns 1 if it reads the same from both
ends, and 0 if it does not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Palindrome

open BetterBound

/-- Register 0 refers to the row. -/
def init (x : List Bool) : State := rowInit x

/-- A final state is correct if register 0 holds 1 when the row equals the same
row read backwards, and 0 when it does not. -/
def Correct (x : List Bool) (s : State) : Prop := answers (x.reverse = x) s

end BetterBound.Problems.Palindrome
