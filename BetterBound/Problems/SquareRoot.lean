import BetterBound.Entry
import BetterBound.Problems.SquareRoot.Task

/-!
# Problem `square-root`: what is the square root, rounded down?

* **Distribution:** n has probability (1/1000001) · (1000000/1000001)^n, 1,000,000 on average.
-/

namespace BetterBound.Problems.SquareRoot

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "square-root"
  title := "What is the square root, rounded down?"
  summary := "The program takes a whole number n, 0 or more, and returns the largest whole \
    number r with r * r at most n. The mean of n is 1,000,000: n has probability \
    (1/1000001) * (1000000/1000001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 20]

end BetterBound.Problems.SquareRoot
