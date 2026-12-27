import BetterBound.Entry
import BetterBound.Problems.CountInversions.Task

/-!
# Problem `count-inversions`: how far is a list from being in order?

* **Distribution:** a list has n numbers with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all lists of one length are equally likely.
-/

namespace BetterBound.Problems.CountInversions

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List (Fin 256)
  args x := args (x.map Fin.val)
  Correct x := Correct (x.map Fin.val)
  dist := Lists.geomUniform (Fin 256) 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "count-inversions"
  title := "How far is a list from being in order?"
  summary := "The program takes a vector of whole numbers from 0 to 255. It returns the number \
    of pairs of places where the earlier number is larger than the later one. Lists have 1,000 \
    numbers on average: the length is n with probability (1/1001) * (1000/1001)^n, and all \
    lists of one length are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.nums [3, 1, 2]]

end BetterBound.Problems.CountInversions
