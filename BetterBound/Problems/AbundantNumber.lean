import BetterBound.Entry
import BetterBound.Problems.AbundantNumber.Task

/-!
# Problem `abundant-number`: is this number abundant?

* **Distribution:** n has probability (1/100,001) · (100,000/100,001)^n, and its mean is
  100,000.
-/

namespace BetterBound.Problems.AbundantNumber

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 100000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "abundant-number"
  title := "Is this number abundant?"
  summary := "A number is abundant if the smaller numbers that divide it add up to \
    more than the number itself. The first one is 12, because 1 + 2 + 3 + 4 + 6 = 16. \
    The program takes a whole number n, 0 or more. It returns #t if n is abundant, and \
    #f otherwise. The mean of n is 100,000: n has probability (1/100001) * \
    (100000/100001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 12]

end BetterBound.Problems.AbundantNumber
