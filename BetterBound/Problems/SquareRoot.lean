import BetterBound.Entry
import BetterBound.Problems.SquareRoot.Reference

/-!
# Problem `square-root`: what is the square root, rounded down?

* **Distribution:** n has probability (1/1000001) · (1000000/1000001)^n, 1,000,000 on average.
* **Reference program:** takes away 1, 3, 5, … for as long as it can (`SquareRoot/Reference.lean`).
-/

namespace BetterBound.Problems.SquareRoot

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000000

theorem oneAnswer : problem.OneAnswer := by
  rintro n _ _ ⟨r, rfl, h1, h2⟩ ⟨q, rfl, h3, h4⟩
  have h5 : r < q + 1 := Nat.mul_self_lt_mul_self_iff.mp (h1.trans_lt h4)
  have h6 : q < r + 1 := Nat.mul_self_lt_mul_self_iff.mp (h3.trans_lt h2)
  rw [show r = q by omega]

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000000 := sizedBy_nat 1000000

/-- A bound on 1,000 times the steps, as a polynomial in n. -/
theorem bound (n : ℕ) : 44 * n + 20501544 ≤
    Lists.polyAt [20501544, 44] n + Lists.polyAt [] n * (0 * n + 0).log2 := by
  simp only [Lists.polyAt]; omega

/-- The reference program takes at most 64,502 steps on average. -/
theorem reference_certified : Certified problem reference 64502 1 :=
  sizedBy.certify_times 1000 [20501544, 44] [] 0 0 0
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "square-root"
  title := "What is the square root, rounded down?"
  summary := "The program takes a whole number n, 0 or more, and returns the largest whole \
    number r with r * r at most n. The mean of n is 1,000,000: n has probability \
    (1/1000001) * (1000000/1000001)^n."
  budget := 2000000
  sample := [.int 20]

end BetterBound.Problems.SquareRoot
