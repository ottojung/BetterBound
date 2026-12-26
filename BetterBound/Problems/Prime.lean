import BetterBound.Problems.Entry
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
  steps. Bounding the mean of n² by 2 · 1,000,001², its score is at most
  12,000,024,000,026, which is the starting record B₀.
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

/-- If every run halts correctly within the polynomial `cs` of n (lowest
coefficient first), the program is correct and its score is at most
`Lists.polyMean 1000000 cs`. -/
theorem certify_of_poly (p : Scheme.Program) (cs : List ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 1024)
    (h : ∀ n, ∃ f, (run p.code f (init n)).status = .halted ∧
      (run p.code f (init n)).steps ≤ Lists.polyAt cs n ∧ Correct n (run p.code f (init n))) :
    Certified problem p (Lists.polyMean 1000000 cs) 1 := by
  refine certify_of_bound problem p (fun n => (Lists.polyAt cs n : ℝ≥0∞)) _ 1
    hvalid hsize trivial (fun n => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h n
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    exact Nats.expect_poly_le 1000000 _ cs (fun _ => le_rfl)

/-- The reference program's certificate: its score is at most
12,000,024,000,026 = B₀. -/
theorem reference_certified : Certified problem reference 12000024000026 1 :=
  certify_of_poly reference [14, 0, 6] reference_valid reference_size fun n => by
    obtain ⟨f, hh, hs, hc⟩ := reference_spec n
    refine ⟨f, hh, le_trans hs (le_of_eq ?_), hc⟩
    simp [Lists.polyAt, List.range_succ]
    ring

/-- What the site says about the problem. -/
def entry : Entry where
  id := "prime"
  title := "Is this number prime?"
  summary := "The program takes a whole number n, 0 or more, and returns 1 if n is \
    prime, and 0 if it is not. Numbers have mean 1,000,000: n has \
    probability (1/1000001) * (1000000/1000001)^n. The program may be at \
    most 1,024 bytes."
  budget := 2000000
  sample := .num 97

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.Prime
