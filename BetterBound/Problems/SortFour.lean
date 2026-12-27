import BetterBound.Entry
import BetterBound.Problems.SortFour.Task

/-!
# Problem `sort-four`: sort four numbers from 0 to 3

* **Distribution:** all 256 inputs are equally likely.
-/

namespace BetterBound.Problems.SortFour

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 256
  args x := args x
  Correct x d := Correct x d
  dist := uniform (Fin 256)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-four"
  title := "Sort four numbers from 0 to 3"
  summary := "The program takes a vector of four whole numbers from 0 to 3. It returns a \
    vector of the same numbers from the smallest to the largest, which may be the input \
    vector itself. All 256 inputs are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.nums [3, 0, 2, 1]]

end BetterBound.Problems.SortFour
