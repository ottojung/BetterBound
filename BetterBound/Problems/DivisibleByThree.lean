import BetterBound.Entry
import BetterBound.Problems.DivisibleByThree.Reference

/-!
# Problem `divisible-by-three`: is a number divisible by 3?

* **Distribution:** n has probability (1/1001) · (1000/1001)^n, 1,000 on average.
* **Reference program:** takes 3 away until the number is 0, 1 or 2
  (`DivisibleByThree/Reference.lean`).
-/

namespace BetterBound.Problems.DivisibleByThree

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- A bound on 3 times the steps, as polynomials in n and its logarithm. -/
theorem bound (n : ℕ) : 8 * n + logs (n + 2) + 21 ≤
    Lists.logsAt [[20, 7], [3, 1]] n (1 * n + 2).log2 := by
  have := logs_le (n + 2)
  simp only [Lists.logsAt, Lists.polyAt, one_mul, add_zero, mul_zero, mul_one]; linarith

/-- The reference program takes at most 6,002 steps on average. -/
theorem reference_certified : Certified problem reference 6002 1 :=
  sizedBy.certify_logs 3 [[20, 7], [3, 1]] 1 2 10
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "divisible-by-three"
  title := "Is a number divisible by 3?"
  summary := "The program takes a whole number n, 0 or more. It returns #t if 3 divides n, and \
    #f otherwise. The mean of n is 1,000: n has probability (1/1001) * (1000/1001)^n."
  budget := 2000000
  sample := [.int 12]

end BetterBound.Problems.DivisibleByThree
