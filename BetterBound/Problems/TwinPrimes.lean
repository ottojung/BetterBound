import BetterBound.Entry
import BetterBound.Problems.TwinPrimes.Task

/-!
# Problem `twin-primes-between-squares`: are there twin primes between these two squares?

* **Distribution:** n has probability (1/1,000,000,001) · (1,000,000,000/1,000,000,001)^n, and
  its mean is 1,000,000,000. With a mean of 100,000 a proof could list a pair of primes for
  every likely n and check them all at once.
-/

namespace BetterBound.Problems.TwinPrimes

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000000000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "twin-primes-between-squares"
  title := "Are there twin primes between these squares?"
  summary := "Two prime numbers are twins if one is 2 more than the other, such as 11 and \
    13. The program takes a whole number n, 0 or more. It returns #t if there are primes p \
    and p + 2 with n * n < p and p + 2 < (n + 1) * (n + 1), and #f otherwise. Nobody knows \
    whether the answer is #t for every n above 122. The mean of n is 1,000,000,000: n has \
    probability (1/1000000001) * (1000000000/1000000001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 3]

end BetterBound.Problems.TwinPrimes
