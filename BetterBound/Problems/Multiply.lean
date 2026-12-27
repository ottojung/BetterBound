import BetterBound.Entry
import BetterBound.Problems.Multiply.Task

/-!
# Problem `multiply`: multiply two numbers

* **Distribution:** two numbers of up to w binary digits, that is, from 0 to 2^w − 1. The
  number w has probability (1/101) · (100/101)^w, 100 on average, and all pairs of numbers
  below 2^w are equally likely.
-/

namespace BetterBound.Problems.Multiply

/-- Two numbers below 2^w. -/
abbrev Pair (w : ℕ) := Fin (2 ^ w) × Fin (2 ^ w)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ w, Pair w
  args x := args x.2.1 x.2.2
  Correct x := Correct x.2.1 x.2.2
  dist := Sized.geomUniform Pair 100

/-- What the site says about the problem. -/
def entry : Entry where
  id := "multiply"
  title := "Multiply two numbers"
  summary := "The program takes two whole numbers, a and b, and returns their product. Both \
    have at most w binary digits, 100 on average: w has probability \
    (1/101) * (100/101)^w, and a and b are any two numbers from 0 to 2^w - 1, all pairs \
    equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.int 12, .int 18]

end BetterBound.Problems.Multiply
