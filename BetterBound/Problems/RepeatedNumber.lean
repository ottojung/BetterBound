import BetterBound.Entry
import BetterBound.Problems.RepeatedNumber.Task

/-!
# Problem `repeated-number`: is some number in the list twice?

* **Distribution:** a list has n numbers with probability (1/101) · (100/101)^n, 100 on average,
  and all lists of one length are equally likely.
-/

namespace BetterBound.Problems.RepeatedNumber

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List (Fin 65536)
  args x := args (x.map Fin.val)
  Correct x := Correct (x.map Fin.val)
  dist := Lists.geomUniform (Fin 65536) 100

/-- What the site says about the problem. -/
def entry : Entry where
  id := "repeated-number"
  title := "Is some number in the list twice?"
  summary := "The program takes a vector of whole numbers from 0 to 65,535. It returns #t if \
    some number is in the vector more than once, and #f otherwise. Lists have 100 numbers on \
    average: the length is n with probability (1/101) * (100/101)^n, and all lists of one \
    length are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.nums [5, 9, 5]]

end BetterBound.Problems.RepeatedNumber
