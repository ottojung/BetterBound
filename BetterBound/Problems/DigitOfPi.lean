import BetterBound.Entry
import BetterBound.Problems.DigitOfPi.Task

/-!
# Problem `digit-of-pi`: what is the n-th digit of π?

* **Distribution:** n has probability (1/1001) · (1000/1001)^n, 1,000 on average.
-/

namespace BetterBound.Problems.DigitOfPi

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "digit-of-pi"
  title := "What is the n-th digit of pi?"
  summary := "The program takes a whole number n, 0 or more, and returns the decimal digit of \
    pi = 3.14159265... that stands n places after the point. For n = 0 that is the 3 in front of \
    the point, and for n = 1 the 1 right after it. The mean of n is 1,000: n has probability \
    (1/1001) * (1000/1001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 4]

end BetterBound.Problems.DigitOfPi
