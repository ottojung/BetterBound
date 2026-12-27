import BetterBound.Entry
import BetterBound.Problems.SortFour.Task

/-!
# Problem `sort-four`: sort four numbers

* **Distribution:** four numbers of up to w binary digits, that is, from 0 to 2^w − 1. The
  number w has probability (1/11) · (10/11)^w, 10 on average, and all choices of four numbers
  below 2^w are equally likely.
-/

namespace BetterBound.Problems.SortFour

/-- Four numbers below 2^w. -/
abbrev Four (w : ℕ) := Fin (2 ^ w) × Fin (2 ^ w) × Fin (2 ^ w) × Fin (2 ^ w)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ w, Four w
  args x := args x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  Correct x := Correct x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  dist := Sized.geomUniform Four 10

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-four"
  title := "Sort four numbers"
  summary := "The program takes a vector of four whole numbers, 0 or more. It returns a \
    vector of the same numbers from the smallest to the largest, which may be the input \
    vector itself. The numbers have at most w binary digits, 10 on average: w has probability \
    (1/11) * (10/11)^w, and the four are any numbers from 0 to 2^w - 1, all choices equally \
    likely."
  severalAnswers := false
  budget := 2000000
  sample := [.nums [300, 5, 42, 5]]

end BetterBound.Problems.SortFour
