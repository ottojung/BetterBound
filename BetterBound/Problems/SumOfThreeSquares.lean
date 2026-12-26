import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.SumOfThreeSquares.Reference

/-!
# Problem `sum-of-three-squares`: is this number the sum of three squares?

* **Input:** a whole number n, 0 or more, in register 0. Every other register
  holds 0, and there are no vectors.
* **Correct answer:** register 0 holds 1 if n = a² + b² + c² for some whole
  numbers, 0 included (`Sum`), and 0 if not.
* **Distribution:** n has mean 1,000,000,000: n has probability
  (1/1,000,000,001) · (1,000,000,000/1,000,000,001)^n.
* **Reference program:** tries every two squares that fit, and looks whether
  the rest is a square (`SumOfThreeSquares/Reference.lean`). It takes at most
  `44 n² + 114 n + 80` steps. The mean of n² is 2,000,000,001,000,000,000, so
  its score is at most 88,000,000,158,000,000,080, which is the starting
  record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.SumOfThreeSquares

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 1000000000
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000000000 := sizedBy_nat 1000000000

/-- The reference program's certificate: its score is at most 88,000,000,158,000,000,080 = B₀. -/
theorem reference_certified : Certified problem reference 88000000158000000080 1 :=
  sizedBy.certify_quadratic 44 114 80 one_pos reference_valid reference_size
    trivial (Meets.one (fun x : ℕ => reference_spec x)
      fun x : ℕ => le_of_eq (by simp only [size, id] <;> ring))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sum-of-three-squares"
  title := "Is this number a sum of three squares?"
  summary := "The program takes a whole number n, 0 or more, and returns 1 if n = a * \
    a + b * b + c * c for some whole numbers a, b and c, and 0 otherwise. Zero is \
    allowed, so 5 = 4 + 1 + 0 counts. The mean of n is 1,000,000,000: n has \
    probability (1/1000000001) * (1000000000/1000000001)^n."
  budget := 2000000
  sample := .num 14

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.SumOfThreeSquares
