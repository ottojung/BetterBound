import BetterBound.Entry
import BetterBound.Problems.Rule30.Task

/-!
# Problem `rule-30`: is the middle cell black?

* **Distribution:** n has probability (1/100001) · (100000/100001)^n, 100,000 on average.
-/

namespace BetterBound.Problems.Rule30

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 100000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "rule-30"
  title := "Is the middle cell black?"
  summary := "An endless line of cells starts all white, apart from one black cell. At each step \
    every cell gets a new colour from the old colours: it turns black if exactly one of these \
    is true: its left neighbour is black; it or its right neighbour is black. This is Stephen \
    Wolfram's Rule 30. The program takes a number of steps n, 0 or more, and returns #t if the \
    cell that was black at the start is black after n steps, and #f otherwise. The mean of n \
    is 100,000: n has probability (1/100001) * (100000/100001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 3]

end BetterBound.Problems.Rule30
