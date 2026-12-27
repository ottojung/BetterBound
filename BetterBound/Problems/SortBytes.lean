import BetterBound.Entry
import BetterBound.Problems.SortBytes.Task

/-!
# Problem `sort-bytes`: sort a list of bytes

* **Distribution:** a list has n numbers with probability (1/1001) · (1000/1001)^n, 1,000
  on average, and all lists of one length are equally likely.
-/

namespace BetterBound.Problems.SortBytes

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List (Fin 256)
  args x := args (x.map Fin.val)
  Correct x := Correct (x.map Fin.val)
  dist := Lists.geomUniform (Fin 256) 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-bytes"
  title := "Sort a list of bytes"
  summary := "The program takes a vector of whole numbers from 0 to 255. It returns a \
    vector of the same numbers from the smallest to the largest, which may be the input \
    vector itself. Lists have 1,000 numbers on average: the length is n with probability \
    (1/1001) * (1000/1001)^n, and all lists of one length are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.nums [200, 3, 77]]

end BetterBound.Problems.SortBytes
