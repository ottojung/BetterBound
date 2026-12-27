import BetterBound.Entry
import BetterBound.Problems.Prime.Task

/-!
# Problem `prime`: is a number prime?

* **Distribution:** numbers have mean 1,000,000: n has probability
  (1/1000001) · (1000000/1000001)^n.
-/

namespace BetterBound.Problems.Prime

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "prime"
  title := "Is this number prime?"
  summary := "The program takes a whole number n, 0 or more. It returns #t if n is prime, \
    and #f if it is not. Numbers have mean 1,000,000: n has probability \
    (1/1000001) * (1000000/1000001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 97]

end BetterBound.Problems.Prime
