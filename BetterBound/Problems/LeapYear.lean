import BetterBound.Entry
import BetterBound.Problems.LeapYear.Task

/-!
# Problem `leap-year`: is it a leap year?

* **Distribution:** all 400 years are equally likely.
-/

namespace BetterBound.Problems.LeapYear

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 400
  args x := args x
  Correct x d := Correct x d
  dist := uniform (Fin 400)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "leap-year"
  title := "Is it a leap year?"
  summary := "The program takes a year, a whole number from 1 to 400. It returns #t if it is a \
    leap year, and #f otherwise. A leap year can be divided by 4. A year that can be divided \
    by 100 is one only if it can also be divided by 400. After 400 years the calendar \
    repeats, so these years stand for all. All 400 are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.int 300]

end BetterBound.Problems.LeapYear
