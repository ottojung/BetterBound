import BetterBound.Entry
import BetterBound.Problems.DivisibleByThree.Task

/-!
# Problem `divisible-by-three`: is a number divisible by 3?

* **Distribution:** n has probability (1/1001) · (1000/1001)^n, 1,000 on average.
-/

namespace BetterBound.Problems.DivisibleByThree

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "divisible-by-three"
  title := "Is a number divisible by 3?"
  summary := "The program takes a whole number n, 0 or more. It returns #t if 3 divides n, and \
    #f otherwise. The mean of n is 1,000: n has probability (1/1001) * (1000/1001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 12]

end BetterBound.Problems.DivisibleByThree
