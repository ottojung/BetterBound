import BetterBound.Entry
import BetterBound.Problems.LargestNumber.Task

/-!
# Problem `largest-number`: what is the largest number of a list?

* **Distribution:** a list has n numbers with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all lists of one length are equally likely.
-/

namespace BetterBound.Problems.LargestNumber

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List (Fin 256)
  args x := args (x.map Fin.val)
  Correct x := Correct (x.map Fin.val)
  dist := Lists.geomUniform (Fin 256) 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "largest-number"
  title := "What is the largest number in a list?"
  summary := "The program takes a vector of whole numbers from 0 to 255. It returns the \
    largest one, or 0 if the vector is empty. Lists have 1,000 numbers on average: the length \
    is n with probability (1/1001) * (1000/1001)^n, and all lists of one length are equally \
    likely."
  severalAnswers := false
  budget := 2000000
  sample := [.nums [7, 200, 31]]

end BetterBound.Problems.LargestNumber
