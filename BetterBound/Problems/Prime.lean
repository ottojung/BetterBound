import BetterBound.Expectations
import BetterBound.Problems.Prime.Reference
import Mathlib.Data.Nat.Prime.Defs

/-!
# Problem `prime`: is a number prime?

* **Input:** a whole number n, 0 or more, in register 0. Every other register
  holds 0, and there are no vectors.
* **Correct answer:** register 0 holds 1 if n is prime, and 0 if it is not.
  `IsPrime` is Mathlib's `Nat.Prime` (`isPrime_iff`).
* **Distribution:** numbers have mean 1,000,000: n has probability
  (1/1000001) · (1000000/1000001)^n.
* **Size cap:** 1,024 bytes. With numbers this large, a table of primes that
  fits covers less than 1% of the inputs.
* **Reference program:** trial division by every number from 2 to n − 1, each
  tested by counting (`Prime/Reference.lean`). It takes at most `6 n² + 14`
  steps. The mean of n² is 2,000,001,000,000, so its score is at most
  12,000,006,000,014, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.Prime

open BetterBound

/-- The statement's primes are Mathlib's. -/
theorem isPrime_iff (n : ℕ) : IsPrime n ↔ Nat.Prime n := by
  rw [Nat.prime_def]
  rfl

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 1000000
  sizeCap := 1024

/-- If every run halts correctly within `a n² + b n + c` steps, the program is
correct and its score is at most `2,000,001,000,000 a + 1,000,000 b + c`. -/
theorem certify_of_quadratic (p : Scheme.Program) (a b c : ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 1024)
    (h : ∀ n, ∃ f, (run p.code f (init n)).status = .halted ∧
      (run p.code f (init n)).steps ≤ a * n * n + b * n + c ∧ Correct n (run p.code f (init n))) :
    Certified problem p (2000001000000 * a + 1000000 * b + c) 1 := by
  refine certify_of_bound problem p (fun n => (a : ℝ≥0∞) * (n : ℕ) * n + b * n + c) _ 1
    hvalid hsize trivial (fun n => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h n
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    change ∑' n, Lists.lengthMass 1000000 n * ((a : ℝ≥0∞) * n * n + b * n + c) ≤ _
    rw [Lists.expect_poly]
    push_cast
    exact le_of_eq (by ring)

/-- The reference program's certificate: its score is at most
12,000,006,000,014 = B₀. -/
theorem reference_certified : Certified problem reference 12000006000014 1 :=
  certify_of_quadratic reference 6 0 14 reference_valid reference_size reference_spec

end BetterBound.Problems.Prime
