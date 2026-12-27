import BetterBound.Entry
import BetterBound.Problems.CountOnes.Task

/-!
# Problem `count-ones`: how many of 8 values are `#t`?

* **Distribution:** all 256 vectors are equally likely.
-/

namespace BetterBound.Problems.CountOnes

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 256
  args x := args x
  Correct x d := d = answer x
  dist := uniform (Fin 256)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "count-ones"
  title := "How many of 8 values are #t?"
  summary := "The program takes a vector of 8 values, each #t or #f, and returns how many \
    of them are #t. All 256 vectors are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.bits [true, false, true, true, false, false, false, false]]

end BetterBound.Problems.CountOnes
