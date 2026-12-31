import BetterBound.Entry
import BetterBound.Problems.FibonacciNumber.Task

/-!
# Problem `fibonacci-number`: what is the n-th Fibonacci number?

* **Distribution:** n has probability (1/10001) · (10000/10001)^n, 10,000 on average.
-/

namespace BetterBound.Problems.FibonacciNumber

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 10000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "fibonacci-number"
  title := "What is the n-th Fibonacci number?"
  summary := "The program takes a whole number n, 0 or more, and returns the n-th Fibonacci \
    number with all its digits. The Fibonacci numbers start with 0 and 1, and each one after \
    that is the sum of the two before it: 0, 1, 1, 2, 3, 5, 8, 13. Counting starts at 0, so for \
    n = 7 the answer is 13. The mean of n is 10,000: n has probability \
    (1/10001) * (10000/10001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 10]

end BetterBound.Problems.FibonacciNumber
