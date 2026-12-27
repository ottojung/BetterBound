import BetterBound.Data

/-!
# The task of `leap-year`

The program takes a year, 1 or later. It returns `#t` if it is a leap year, and `#f` if not.
This file uses only Lean's core library.
-/

namespace BetterBound.Problems.LeapYear

/-- A leap year can be divided by 4. A year that can be divided by 100 is one only if
it can also be divided by 400. -/
def Leap (year : Nat) : Prop := year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0)

instance (year : Nat) : Decidable (Leap year) := by unfold Leap; infer_instance

def args (year : Nat) : List Data := [.int year]

def Correct (year : Nat) (d : Data) : Prop := d.Says (Leap year)

example : Leap 2028 ∧ Leap 2000 ∧ ¬ Leap 1900 ∧ ¬ Leap 2027 := by decide

end BetterBound.Problems.LeapYear
