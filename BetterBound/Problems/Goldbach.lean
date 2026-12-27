import BetterBound.Entry
import BetterBound.Problems.Goldbach.Task

/-!
# Problem `goldbach`: is every even number up to m the sum of two primes?

* **Distribution:** numbers have mean a million million: m has probability
  (1/(10¹² + 1)) · (10¹²/(10¹² + 1))^m. Numbers this large keep any range that a proof can
  check inside its budget to a tiny share of the inputs: even a check of every even number up
  to a thousand million, far more than the budget allows, covers about 0.1% of them.

Goldbach's conjecture says that the answer is always `#t`, but nobody has proved it. A proof
would let a program answer `#t` at once.
-/

namespace BetterBound.Problems.Goldbach

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000000000000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "goldbach"
  title := "Is every even number up to m a sum of two primes?"
  summary := "The program takes a whole number m, 0 or more. It returns #t if every even \
    number from 4 to m is the sum of two primes, and #f if one is not. Numbers have mean a \
    million million: m has probability (1/(10^12 + 1)) * (10^12/(10^12 + 1))^m. Goldbach's \
    conjecture says that the answer is always #t, but nobody has proved it."
  severalAnswers := false
  budget := 2000000
  sample := [.int 20]

end BetterBound.Problems.Goldbach
