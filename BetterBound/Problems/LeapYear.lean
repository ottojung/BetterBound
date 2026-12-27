import BetterBound.Entry
import BetterBound.Problems.LeapYear.Task

/-!
# Problem `leap-year`: is it a leap year?

* **Distribution:** years are 2,000 on average: year x + 1 has probability
  (1/2000) · (1999/2000)^x.
-/

namespace BetterBound.Problems.LeapYear

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args x := args (x + 1)
  Correct x := Correct (x + 1)
  dist := Nats.geom 1999

/-- What the site says about the problem. -/
def entry : Entry where
  id := "leap-year"
  title := "Is it a leap year?"
  summary := "The program takes a year, a whole number from 1 on. It returns #t if it is a \
    leap year, and #f otherwise. A leap year can be divided by 4. A year that can be divided \
    by 100 is one only if it can also be divided by 400. The mean of the years is 2,000: \
    year x + 1 has probability (1/2000) * (1999/2000)^x."
  severalAnswers := false
  budget := 2000000
  sample := [.int 1900]

end BetterBound.Problems.LeapYear
