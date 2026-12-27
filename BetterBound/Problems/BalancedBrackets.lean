import BetterBound.Entry
import BetterBound.Problems.BalancedBrackets.Task

/-!
# Problem `balanced-brackets`: does every bracket have its partner?

* **Distribution:** rows have 1,000 brackets on average: the length is n with probability
  (1/1001) · (1000/1001)^n, and all rows of one length are equally likely.
-/

namespace BetterBound.Problems.BalancedBrackets

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Bool
  args := args
  Correct := Correct
  dist := Lists.geomUniform Bool 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "balanced-brackets"
  title := "Are the brackets balanced?"
  summary := "The program takes a vector that stands for a row of brackets, #t for ( and #f \
    for ). It returns #t if the row is balanced, so that every bracket has its partner, as in \
    (()()), and #f otherwise. The empty row is balanced. Rows have 1,000 brackets on \
    average: the length is n with probability (1/1001) * (1000/1001)^n, and all rows of one \
    length are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.bits [true, true, false, true, false, false]]

end BetterBound.Problems.BalancedBrackets
