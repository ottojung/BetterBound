import BetterBound.Entry
import BetterBound.Problems.SortBits.Task

/-!
# Problem `sort-bits`: put a list of 0s and 1s in order

* **Distribution:** a list has n numbers with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all lists of one length are equally likely.
-/

namespace BetterBound.Problems.SortBits

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List (Fin 2)
  args x := args (x.map Fin.val)
  Correct x := Correct (x.map Fin.val)
  dist := Lists.geomUniform (Fin 2) 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-bits"
  title := "Put a list of 0s and 1s in order"
  summary := "The program takes a vector of the numbers 0 and 1. It returns a vector of the \
    same numbers in order, all the 0s and then all the 1s, which may be the input vector \
    itself. Lists have 1,000 numbers on average: the length is n with probability (1/1001) * \
    (1000/1001)^n, and all lists of one length are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.nums [1, 0, 1]]

end BetterBound.Problems.SortBits
