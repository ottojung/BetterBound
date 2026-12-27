import BetterBound.Entry
import BetterBound.Problems.MultiplySmall.Task

/-!
# Problem `multiply-small`: multiply two numbers from 0 to 15

* **Distribution:** all 256 pairs are equally likely.
-/

namespace BetterBound.Problems.MultiplySmall

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 256
  args x := args x
  Correct x d := d = answer x
  dist := uniform (Fin 256)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "multiply-small"
  title := "Multiply two small numbers"
  summary := "The program takes two whole numbers from 0 to 15 and returns their product. All \
    256 pairs are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.int 9, .int 4]

end BetterBound.Problems.MultiplySmall
