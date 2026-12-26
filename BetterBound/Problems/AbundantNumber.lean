import BetterBound.Entry
import BetterBound.Problems.AbundantNumber.Reference

/-!
# Problem `abundant-number`: is this number abundant?

* **Distribution:** n has probability (1/100,001) · (100,000/100,001)^n, and its mean is
  100,000.
* **Reference program:** tries every smaller number, and adds up those that divide n
  (`AbundantNumber/Reference.lean`).
-/

namespace BetterBound.Problems.AbundantNumber

open Divides

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 100000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id (α := ℕ)

theorem sizedBy : SizedBy problem size 100000 := sizedBy_nat 100000

/-- 200 times the program's bound, as polynomials in n and the logarithm of n. -/
theorem bound (n : ℕ) :
    200 * (tries (10 + n.log2) n 1 (n - 1) + n * perNumber n + 2 * n.log2 + 11) ≤
      Lists.polyAt [2200, 7165] n + Lists.polyAt [400, 2811] n * (1 * n + 0).log2 +
        Lists.polyAt [0, 228] n * (1 * n + 0).log2 ^ 2 := by
  have h1 := tries_all (10 + n.log2) n n.log2
  have h2 := tries_mono (10 + n.log2) n 1 (j := n - 1) (k := 2 ^ (n.log2 + 1) - 1)
    (by have := Nat.lt_log2_self (n := n); omega)
  simp only [Lists.polyAt, perNumber, one_mul, add_zero]
  linarith

/-- The reference program takes at most 63,363,765 steps on average. -/
theorem reference_certified : Certified problem reference 63363765 1 :=
  sizedBy.certify_sq 200 [2200, 7165] [400, 2811] [0, 228] 1 0 17
    (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left 200 h2) (bound x)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "abundant-number"
  title := "Is this number abundant?"
  summary := "A number is abundant if the smaller numbers that divide it add up to \
    more than the number itself. The first one is 12, because 1 + 2 + 3 + 4 + 6 = 16. \
    The program takes a whole number n, 0 or more. It returns #t if n is abundant, and \
    #f otherwise. The mean of n is 100,000: n has probability (1/100001) * \
    (100000/100001)^n."
  budget := 2000000
  sample := [.int 12]

end BetterBound.Problems.AbundantNumber
