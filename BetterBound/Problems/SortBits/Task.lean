import BetterBound.Problems.Inputs

/-!
# The task of `sort-bits`

The program takes a row of 0s and 1s and returns the same digits in order: all
the 0s, then all the 1s. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.SortBits

open BetterBound

/-- Register 0 refers to the row; every other register holds 0. -/
def init (x : List Bool) : State := rowInit x

/-- The row in order: its 0s, then its 1s. -/
def sorted (x : List Bool) : List Bool :=
  List.replicate (x.count false) false ++ List.replicate (x.count true) true

/-- A final state is correct if register 0 refers to a row holding the input's
digits in order. -/
def Correct (x : List Bool) (s : State) : Prop := answerRow s = some (sorted x)

example : sorted [true, false, true, false, false] = [false, false, false, true, true] := rfl

end BetterBound.Problems.SortBits
