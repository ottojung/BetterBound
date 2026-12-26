import BetterBound.EveryInput

/-!
# The task of `leap-year`

The program takes a year from 1 to 400. It returns `#t` if it is a leap year, and `#f` if not.
After 400 years the calendar repeats, so these years stand for all. This file uses only Lean's
core library.
-/

namespace BetterBound.Problems.LeapYear

/-- A leap year can be divided by 4. A year that can be divided by 100 is one only if
it can also be divided by 400. -/
def Leap (year : Nat) : Prop := year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0)

instance (year : Nat) : Decidable (Leap year) := by unfold Leap; infer_instance

/-- Input `x`, from 0 to 399, is the year `x + 1`. -/
def args (x : Nat) : List Data := [.int (x + 1)]

def Correct (x : Nat) (d : Data) : Prop := d.Says (Leap (x + 1))

/-- Every input, with its answer: a program can be run on all of them. -/
def listing : Listing := ⟨400, args, fun x => .bool (Leap (x + 1))⟩

example : Leap 2028 ∧ Leap 2000 ∧ ¬ Leap 1900 ∧ ¬ Leap 2027 := by decide

end BetterBound.Problems.LeapYear
