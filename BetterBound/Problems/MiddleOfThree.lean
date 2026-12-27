import BetterBound.Entry
import BetterBound.Problems.MiddleOfThree.Task

/-!
# Problem `middle-of-three`: which of three numbers is in the middle?

* **Distribution:** three numbers of up to w binary digits, that is, from 0 to 2^w − 1. The
  number w has probability (1/11) · (10/11)^w, 10 on average, and all triples of numbers
  below 2^w are equally likely.
-/

namespace BetterBound.Problems.MiddleOfThree

/-- Three numbers below 2^w. -/
abbrev Triple (w : ℕ) := Fin (2 ^ w) × Fin (2 ^ w) × Fin (2 ^ w)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ w, Triple w
  args x := args x.2.1 x.2.2.1 x.2.2.2
  Correct x := Correct x.2.1 x.2.2.1 x.2.2.2
  dist := Sized.geomUniform Triple 10

/-- What the site says about the problem. -/
def entry : Entry where
  id := "middle-of-three"
  title := "Which of three numbers is in the middle?"
  summary := "The program takes three whole numbers, 0 or more. It returns the middle one: the \
    one that is second when the three are put in order. They have at most w binary digits, \
    10 on average: w has probability (1/11) * (10/11)^w, and the three are any numbers from \
    0 to 2^w - 1, all triples equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.int 40, .int 7, .int 912]

end BetterBound.Problems.MiddleOfThree
