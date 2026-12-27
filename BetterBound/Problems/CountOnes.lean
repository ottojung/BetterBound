import BetterBound.Entry
import BetterBound.Problems.CountOnes.Task

/-!
# Problem `count-ones`: how many values are `#t`?

* **Distribution:** a vector has n cells with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all vectors of one length are equally likely.
-/

namespace BetterBound.Problems.CountOnes

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Bool
  args := args
  Correct := Correct
  dist := Lists.geomUniform Bool 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "count-ones"
  title := "How many values are #t?"
  summary := "The program takes a vector of #t and #f, and returns how many of its cells are \
    #t. Vectors have 1,000 cells on average: the length is n with probability \
    (1/1001) * (1000/1001)^n, and all vectors of one length are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.bits [true, false, true, true, false]]

end BetterBound.Problems.CountOnes
