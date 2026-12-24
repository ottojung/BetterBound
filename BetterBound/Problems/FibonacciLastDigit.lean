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
* **Size cap:** 10,240 bytes.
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
  sizedBy.certify_quadratic 0 72 9 one_pos reference_valid reference_size trivial
    fun x => by
      obtain ⟨f, h1, h2, h3⟩ := reference_spec x
      exact ⟨f, h1, by change _ ≤ _; dsimp only [size]; linarith, h3⟩

end BetterBound.Problems.FibonacciLastDigit
