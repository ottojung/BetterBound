import BetterBound.Entry
import BetterBound.Problems.FibonacciLastDigit.Task

/-!
# Problem `fibonacci-last-digit`: what digit does a Fibonacci number end in?

* **Distribution:** n has probability (1/1001) · (1000/1001)^n, 1,000 on average.
-/

namespace BetterBound.Problems.FibonacciLastDigit

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "fibonacci-last-digit"
  title := "What digit does a Fibonacci number end in?"
  summary := "The Fibonacci numbers start with 0 and 1, and each one after that is the sum of \
    the two before it: 0, 1, 1, 2, 3, 5, 8, 13. The program takes a whole number n, 0 or \
    more, and returns the last decimal digit of the n-th one, counting from 0. The mean of n \
    is 1,000: n has probability (1/1001) * (1000/1001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 7]

end BetterBound.Problems.FibonacciLastDigit
