import BetterBound.Entry
import BetterBound.Problems.FibonacciLastDigit.Reference

/-!
# Problem `fibonacci-last-digit`: what digit does a Fibonacci number end in?

* **Distribution:** n has probability (1/1001) · (1000/1001)^n, 1,000 on average.
* **Reference program:** walks from number to number, keeping only last digits
  (`FibonacciLastDigit/Reference.lean`).
-/

namespace BetterBound.Problems.FibonacciLastDigit

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ h h' => h.trans h'.symm

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- The program's bound, as polynomials in n and its logarithm. -/
theorem bound (n : ℕ) : 31 * n + logs n + 6 ≤
    Lists.polyAt [7, 30] n + Lists.polyAt [1, 1] n * (1 * n + 0).log2 := by
  have := logs_le n
  simp only [Lists.polyAt, one_mul, add_zero, mul_zero, mul_one]; linarith

/-- The reference program takes at most 40,972 steps on average. -/
theorem reference_certified : Certified problem reference 40972 1 :=
  sizedBy.certify [7, 30] [1, 1] 1 0 10
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "fibonacci-last-digit"
  title := "What digit does a Fibonacci number end in?"
  summary := "The Fibonacci numbers start with 0 and 1, and each one after that is the sum of \
    the two before it: 0, 1, 1, 2, 3, 5, 8, 13. The program takes a whole number n, 0 or \
    more, and returns the last decimal digit of the n-th one, counting from 0. The mean of n \
    is 1,000: n has probability (1/1001) * (1000/1001)^n."
  budget := 2000000
  sample := [.int 7]

end BetterBound.Problems.FibonacciLastDigit
