import BetterBound.EveryInput

/-!
# The task of `leap-year`

The program takes a year from 1 to 400 and returns 1 if it is a leap year and 0 if
not. After 400 years the calendar repeats, so these years stand for all. This file
uses only Lean's core library.
-/

namespace BetterBound.Problems.LeapYear

open BetterBound

/-- A leap year can be divided by 4. A year that can be divided by 100 is one only if
it can also be divided by 400. -/
def Leap (year : Nat) : Prop := year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0)

instance (year : Nat) : Decidable (Leap year) := by unfold Leap; infer_instance

/-- Input `x`, from 0 to 399, is the year `x + 1`, in register 0. -/
def init (x : Nat) : State := numInit (x + 1)

/-- A final state is correct if register 0 holds 1 for a leap year and 0 for any
other. -/
def Correct (x : Nat) (s : State) : Prop := answers (Leap (x + 1)) s

/-- Every year, with its answer: the checker can run a program on all of them. -/
def listing : Listing where
  count := 400
  input x := .num (x + 1)
  answer x := .num (if Leap (x + 1) then 1 else 0)

example : Leap 2028 ∧ Leap 2000 ∧ ¬ Leap 1900 ∧ ¬ Leap 2027 := by decide

end BetterBound.Problems.LeapYear
