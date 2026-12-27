import BetterBound.Entry
import BetterBound.Problems.ContainsOne.Task

/-!
# Problem `contains-one`: does the vector contain `#t`?

* **Distribution:** a vector of length n has probability 1/2^(2n+1). Its length is n with
  probability 1/2^(n+1), 1 on average, and all vectors of one length are equally likely.
-/

namespace BetterBound.Problems.ContainsOne

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Bool
  args := args
  Correct := Correct
  dist := Lists.geomUniform Bool 1

/-- What the site says about the problem. -/
def entry : Entry where
  id := "contains-one"
  title := "Does a vector contain #t?"
  summary := "The program takes a vector of #t and #f. It returns #t if the vector \
    contains #t, and #f otherwise. A vector of length n has probability 1/2^(2n+1): its \
    length is n with probability 1/2^(n+1), and all vectors of one length are equally \
    likely."
  severalAnswers := false
  budget := 100000
  sample := [.bits [false, false, true, false]]

end BetterBound.Problems.ContainsOne
