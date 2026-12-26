import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.FibonacciLastDigit.Reference

/-!
# Problem `fibonacci-last-digit`: what does a Fibonacci number end in?

* **Input:** a whole number n, 0 or more, in register 0. Every other register
  holds 0, and there are no vectors.
* **Correct answer:** register 0 holds the last decimal digit of the n-th
  Fibonacci number (`fib`).
* **Distribution:** n has mean 1,000: n has probability (1/1,001) ·
  (1,000/1,001)^n.
* **Reference program:** walks from number to number, keeping only last digits
  (`FibonacciLastDigit/Reference.lean`). It takes at most `72 n + 9` steps, so
  its score is at most 72,009, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.FibonacciLastDigit

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 1000
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- The reference program's certificate: its score is at most 72,009 = B₀. -/
theorem reference_certified : Certified problem reference 72009 1 :=
  sizedBy.certify_quadratic 0 72 9 one_pos reference_valid reference_size
    trivial (Meets.one (fun x : ℕ => reference_spec x)
      fun x : ℕ => le_of_eq (by simp only [size, id] <;> ring))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "fibonacci-last-digit"
  title := "What digit does a Fibonacci number end in?"
  summary := "The Fibonacci numbers start with 0 and 1, and each one after that is \
    the sum of the two before it: 0, 1, 1, 2, 3, 5, 8, 13. The program takes a whole \
    number n, 0 or more, and returns the last decimal digit of the n-th one, counting \
    from 0. The mean of n is 1,000: n has probability (1/1001) * (1000/1001)^n."
  budget := 2000000
  sample := .num 7

theorem oneAnswer : OneAnswer problem := .number fun _ _ h => h

end BetterBound.Problems.FibonacciLastDigit
