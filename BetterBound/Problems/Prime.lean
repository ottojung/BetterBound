import BetterBound.Entry
import BetterBound.Problems.Prime.Takes
import Mathlib.Data.Nat.Prime.Defs

/-!
# Problem `prime`: is a number prime?

* **Distribution:** numbers have mean 1,000,000: n has probability
  (1/1000001) · (1000000/1000001)^n.
* **Reference program:** tries every number from 2 up to n - 1, and takes it away from n again
  and again to see whether it divides n (`Prime/Reference.lean`). How often it takes a number
  away in all is worked out in `Prime/Takes.lean`.
-/

namespace BetterBound.Problems.Prime

/-- The task's primes are Mathlib's. -/
theorem isPrime_iff (n : ℕ) : IsPrime n ↔ Nat.Prime n := by
  rw [Nat.prime_def]
  rfl

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size (n : problem.Input) : ℕ := n

theorem sizedBy : SizedBy problem size 1000000 := sizedBy_nat 1000000

/-- Ten times the program's bound, with a polynomial for each power of the logarithm. -/
theorem bound (n : ℕ) : 10 * (cost n + 12) ≤
    Lists.logsAt [[120, 270], [0, 114], [0, 14]] n (1 * n + 0).log2 := by
  simp only [Lists.logsAt, Lists.polyAt, one_mul, add_zero, mul_zero, zero_add]
  linarith [cost_le (le_refl n.log2)]

/-- The reference program takes at most 879,854,574 steps on average. -/
theorem reference_certified : Certified problem reference 879854574 1 :=
  sizedBy.certify_logs 10 [[120, 270], [0, 114], [0, 14]] 1 0 20 (by decide +kernel)
    (by decide +kernel) trivial
    (fun n => (spec n).mono fun _ _ ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left 10 h2) (bound n)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "prime"
  title := "Is this number prime?"
  summary := "The program takes a whole number n, 0 or more. It returns #t if n is prime, \
    and #f if it is not. Numbers have mean 1,000,000: n has probability \
    (1/1000001) * (1000000/1000001)^n."
  budget := 2000000
  sample := [.int 97]

end BetterBound.Problems.Prime
