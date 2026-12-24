import BetterBound.Problems.Certify
import BetterBound.Problems.ThreeSquares.Reference

/-!
# Problem `three-squares`: is this number the sum of three squares?

* **Input:** a whole number n, 0 or more, in register 0. Every other register
  holds 0, and there are no vectors.
* **Correct answer:** register 0 holds 1 if n = a² + b² + c² for some whole
  numbers, 0 included (`Sum`), and 0 if not.
* **Distribution:** n has mean 100: n has probability (1/101) · (100/101)^n.
* **Size cap:** 10,240 bytes.
* **Reference program:** tries every two squares that fit, and looks whether
  the rest is a square (`ThreeSquares/Reference.lean`). It takes at most `44
  n² + 114 n + 80` steps. The mean of n² is 20,100, so its score is at most
  895,880, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.ThreeSquares

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 100
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 100 := sizedBy_nat 100

/-- The reference program's certificate: its score is at most 895,880 = B₀. -/
theorem reference_certified : Certified problem reference 895880 1 :=
  sizedBy.certify_quadratic 44 114 80 one_pos reference_valid reference_size trivial
    fun x => by
      obtain ⟨f, h1, h2, h3⟩ := reference_spec x
      exact ⟨f, h1, by change _ ≤ _; dsimp only [size]; linarith, h3⟩

end BetterBound.Problems.ThreeSquares
