import BetterBound.Entry
import BetterBound.Problems.MiddleOfThree.Task

/-!
# Problem `middle-of-three`: which of three numbers is in the middle?

* **Distribution:** all 512 inputs are equally likely.
-/

namespace BetterBound.Problems.MiddleOfThree

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 512
  args x := args x
  Correct x d := Correct x d
  dist := uniform (Fin 512)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "middle-of-three"
  title := "Which of three numbers is in the middle?"
  summary := "The program takes three whole numbers from 0 to 7. It returns the middle one: the \
    one that is second when the three are put in order. All 512 inputs are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.int 4, .int 1, .int 6]

end BetterBound.Problems.MiddleOfThree
