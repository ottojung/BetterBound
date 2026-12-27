import BetterBound.Entry
import BetterBound.Problems.BestTrade.Task

/-!
# Problem `best-trade`: what was the best trade?

* **Distribution:** a list has n days with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all lists of one length are equally likely.
-/

namespace BetterBound.Problems.BestTrade

/-- How the price changes each day: `true` stands for a day it goes up. -/
def changes (x : List Bool) : List ℤ := x.map fun up => if up then 1 else -1

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Bool
  args x := args (changes x)
  Correct x := Correct (changes x)
  dist := Lists.geomUniform Bool 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "best-trade"
  title := "What was the best trade?"
  summary := "A price goes up or down by 1 every day. The program takes a vector with one \
    number for each day, 1 for up and -1 for down. It returns the most that one purchase and \
    one later sale could have gained: the largest total change over some days in a row, or 0 \
    if no days in a row have a positive total. Vectors have 1,000 days on average: the length \
    is n with probability (1/1001) * (1000/1001)^n, and all vectors of one length are equally \
    likely."
  severalAnswers := false
  budget := 2000000
  sample := [.ints [1, -1, 1]]

end BetterBound.Problems.BestTrade
