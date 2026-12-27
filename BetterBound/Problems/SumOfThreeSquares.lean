import BetterBound.Entry
import BetterBound.Problems.SumOfThreeSquares.Task

/-!
# Problem `sum-of-three-squares`: is this number the sum of three squares?

* **Distribution:** n has probability (1/1,000,000,001) · (1,000,000,000/1,000,000,001)^n, and
  its mean is 1,000,000,000.

The three loops together take as many rounds as there are points with whole coordinates, 0 or
more, in a ball whose radius is the root of n, a little more than an eighth of its volume.
-/

namespace BetterBound.Problems.SumOfThreeSquares

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000000000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sum-of-three-squares"
  title := "Is this number a sum of three squares?"
  summary := "The program takes a whole number n, 0 or more. It returns #t if n = a * a + \
    b * b + c * c for some whole numbers a, b and c, and #f otherwise. Zero is allowed, so \
    5 = 4 + 1 + 0 counts. The mean of n is 1,000,000,000: n has probability \
    (1/1000000001) * (1000000000/1000000001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 14]

end BetterBound.Problems.SumOfThreeSquares
