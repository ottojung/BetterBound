import BetterBound.Entry
import BetterBound.Problems.Multiply.Reference

/-!
# Problem `multiply`: multiply two numbers

* **Distribution:** two numbers of up to w binary digits, that is, from 0 to 2^w − 1. The
  number w has probability (1/101) · (100/101)^w, 100 on average, and all pairs of numbers
  below 2^w are equally likely.
* **Reference program:** goes through the binary digits of the first number and adds up
  doubles of the second one (`Multiply/Reference.lean`).
-/

namespace BetterBound.Problems.Multiply

/-- Two numbers below 2^w. -/
abbrev Pair (w : ℕ) := Fin (2 ^ w) × Fin (2 ^ w)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ w, Pair w
  args x := args x.2.1 x.2.2
  Correct x := Correct x.2.1 x.2.2
  dist := Sized.geomUniform Pair 100

theorem oneAnswer : problem.OneAnswer := fun _ _ _ h h' => h.trans h'.symm

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 100 := sizedBy_sized Pair 100

/-- The program's bound, as polynomials in the number of digits and its logarithm. -/
theorem bound (w : ℕ) : w * (round w + w) + w.log2 + w + 12 =
    Lists.polyAt [12, 24, 3] w + Lists.polyAt [1, 2] w * (1 * w + 0).log2 := by
  simp only [Lists.polyAt, round, one_mul, add_zero]; ring

/-- The reference program takes at most 64,233 steps on average. -/
theorem reference_certified : Certified problem reference 64233 1 :=
  sizedBy.certify [12, 24, 3] [1, 2] 1 0 7 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x.1 x.2.1 x.2.2 x.2.1.isLt x.2.2.isLt).mono
      fun d n ⟨h1, h2⟩ => ⟨h1, le_of_le_of_eq h2 (bound _)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "multiply"
  title := "Multiply two numbers"
  summary := "The program takes two whole numbers, a and b, and returns their product. Both \
    have at most w binary digits, 100 on average: w has probability \
    (1/101) * (100/101)^w, and a and b are any two numbers from 0 to 2^w - 1, all pairs \
    equally likely."
  budget := 2000000
  sample := [.int 12, .int 18]

end BetterBound.Problems.Multiply
