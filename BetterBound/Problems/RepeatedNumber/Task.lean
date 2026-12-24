import BetterBound.Problems.Rows

/-!
# The task of `repeated-number` and `repeated-number-low-memory`

The program takes a list of whole numbers from 0 to 65,535 and returns 1 if some
number is in the list more than once, and 0 if all are different. This file uses
only Lean's core library.

The row holds the numbers one after another, 16 binary digits each, the lowest
first.
-/

namespace BetterBound.Problems.RepeatedNumber

open BetterBound

/-- Register 0 refers to the row of numbers. -/
def init (xs : List Nat) : State := rowInit (numbersRow 16 xs)

/-- Some number stands at two different places of the list. -/
def Repeated (xs : List Nat) : Prop :=
  ∃ n a b c, xs = a ++ n :: b ++ n :: c

/-- A final state is correct if register 0 holds 1 when some number is repeated,
and 0 when not. -/
def Correct (xs : List Nat) (s : State) : Prop := answers (Repeated xs) s

example : Repeated [7, 5, 9, 5] := ⟨5, [7], [9], [], rfl⟩

end BetterBound.Problems.RepeatedNumber
