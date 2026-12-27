import BetterBound.Entry
import BetterBound.Problems.FewestCoins.Task

/-!
# Problem `fewest-coins`: how few coins make this amount?

* **Distribution:** n has probability (1/1001) · (1000/1001)^n, 1,000 on average.
-/

namespace BetterBound.Problems.FewestCoins

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "fewest-coins"
  title := "How few coins make this amount?"
  summary := "The program takes an amount of n cents, 0 or more, and returns the smallest \
    number of coins that add up to it exactly, with coins of 1, 5, 10 and 25 cents and as \
    many of each as needed. The mean of n is 1,000: n has probability \
    (1/1001) * (1000/1001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 30]

end BetterBound.Problems.FewestCoins
