import BetterBound.Problems.Certify
import BetterBound.Problems.SquareRoot.Reference

/-!
# Problem `square-root`: what is the square root, rounded down?

* **Input:** a whole number n, 0 or more, in register 0. Every other register
  holds 0, and there are no vectors.
* **Correct answer:** register 0 holds the largest r with r · r ≤ n.
* **Distribution:** n has mean 1,000,000: n has probability (1/1,000,001) ·
  (1,000,000/1,000,001)^n.
* **Size cap:** 10,240 bytes.
* **Reference program:** takes away 1, 3, 5, … for as long as it can, one unit
  at a time (`SquareRoot/Reference.lean`). It takes at most `14 n + 12` steps,
  so its score is at most 14,000,012, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.SquareRoot

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 1000000
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000000 := sizedBy_nat 1000000

/-- The reference program's certificate: its score is at most 14,000,012 = B₀. -/
theorem reference_certified : Certified problem reference 14000012 1 :=
  sizedBy.certify_quadratic 0 14 12 one_pos reference_valid reference_size trivial
    fun x => by
      obtain ⟨f, h1, h2, h3⟩ := reference_spec x
      exact ⟨f, h1, by change _ ≤ _; dsimp only [size]; linarith, h3⟩

end BetterBound.Problems.SquareRoot
