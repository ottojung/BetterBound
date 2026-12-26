import BetterBound.Entry
import BetterBound.Problems.TwinPrimes.Reference

/-!
# Problem `twin-primes-between-squares`: are there twin primes between these two squares?

* **Distribution:** n has probability (1/1,000,000,001) · (1,000,000,000/1,000,000,001)^n, and
  its mean is 1,000,000,000. With a mean of 100,000 a proof could list a pair of primes for
  every likely n and check them all at once.
* **Reference program:** tests every number between the squares for divisors from 2 to n, and
  looks for two primes that are 2 apart (`TwinPrimes/Reference.lean`).
-/

namespace BetterBound.Problems.TwinPrimes

open Divides

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000000000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id (α := ℕ)

theorem sizedBy : SizedBy problem size 1000000000 := sizedBy_nat 1000000000

/-- 100 times the program's bound, as polynomials in n and the logarithm of n. -/
theorem bound (n : ℕ) :
    100 * (2 * n * perNumber n + n * (13 + 3 * n.log2) + 3 * n.log2 + 40) ≤
      Lists.polyAt [4000, 7300, 5160, 180] n +
        Lists.polyAt [300, 1100, 4156, 1778] n * (1 * n + 0).log2 +
          Lists.polyAt [0, 0, 760, 380] n * (1 * n + 0).log2 ^ 2 := by
  simp only [Lists.polyAt, one_mul, add_zero, zero_add, mul_zero]
  rcases n with _ | m
  · simp
  have h1 := tries_all (11 + 2 * (m + 1).log2) ((m + 1) * (m + 1) + 2 * (m + 1)) (m + 1).log2
  have h2 := tries_mono (11 + 2 * (m + 1).log2) ((m + 1) * (m + 1) + 2 * (m + 1)) 1 (j := m + 1)
    (k := 2 ^ ((m + 1).log2 + 1) - 1) (by have := Nat.lt_log2_self (n := m + 1); omega)
  rw [tries, show Nat.log2 1 = 0 by decide, Nat.div_one] at h2
  simp only [perNumber, perDivisor, Nat.add_sub_cancel]
  generalize (m + 1).log2 = l at *
  generalize tries (11 + 2 * l) ((m + 1) * (m + 1) + 2 * (m + 1)) (1 + 1) m = a at *
  generalize tries (11 + 2 * l) ((m + 1) * (m + 1) + 2 * (m + 1)) 1 (2 ^ (l + 1) - 1) = b at *
  generalize m + 1 = n at *
  have h3 : 200 * a ≤ (n * n + 2 * n) * (380 * l ^ 2 + 1778 * l + 180) := by linarith
  have := Nat.mul_le_mul_left n h3
  linarith

/-- The reference program takes at most 26,576,884,887,180,322,482,023,131,034,105 steps on
average. -/
theorem reference_certified : Certified problem reference 26576884887180322482023131034105 1 :=
  sizedBy.certify_sq 100 [4000, 7300, 5160, 180] [300, 1100, 4156, 1778] [0, 0, 760, 380] 1 0 31
    (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left _ h2) (bound x)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "twin-primes-between-squares"
  title := "Are there twin primes between these squares?"
  summary := "Two prime numbers are twins if one is 2 more than the other, such as 11 and \
    13. The program takes a whole number n, 0 or more. It returns #t if there are primes p \
    and p + 2 with n * n < p and p + 2 < (n + 1) * (n + 1), and #f otherwise. Nobody knows \
    whether the answer is #t for every n above 122. The mean of n is 1,000,000,000: n has \
    probability (1/1000000001) * (1000000000/1000000001)^n."
  budget := 2000000
  sample := [.int 3]

end BetterBound.Problems.TwinPrimes
