import BetterBound.Expectations
import BetterBound.Problems.Goldbach.Reference

/-!
# Problem `goldbach`: is every even number up to m the sum of two primes?

* **Input:** a whole number m, 0 or more, in register 0. Every other register
  holds 0, and there are no vectors.
* **Correct answer:** register 0 holds 1 if every even number from 4 to m is
  the sum of two primes, and 0 if one is not.
* **Distribution:** numbers have mean 100: m has probability
  (1/101) · (100/101)^m.
* **Size cap:** 10,240 bytes.
* **Reference program:** for each even number, tries every split into two
  numbers and tests both by trial division (`Goldbach/Reference.lean`). It takes
  at most `12 m⁴ + 14 m³ + 20 m² + 10 m + 26` steps. A cost of at most m^d has
  mean at most d! · 101^d, so its score is at most 30,056,349,848, which is the
  starting record B₀.

A proof of Goldbach's conjecture would let a program answer 1 at once
(`certified_of_conjecture`).
-/

open scoped ENNReal

namespace BetterBound.Problems.Goldbach

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 100
  sizeCap := 10240

/-- If every run halts correctly within the polynomial `cs` of m (lowest
coefficient first), the program is correct and its score is at most
`Lists.polyMean 100 cs`. -/
theorem certify_of_poly (p : Scheme.Program) (cs : List ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ m, ∃ f, (run p.code f (init m)).status = .halted ∧
      (run p.code f (init m)).steps ≤ Lists.polyAt cs m ∧ Correct m (run p.code f (init m))) :
    Certified problem p (Lists.polyMean 100 cs) 1 := by
  refine certify_of_bound problem p (fun m => (Lists.polyAt cs m : ℝ≥0∞)) _ 1
    hvalid hsize trivial (fun m => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h m
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    exact Nats.expect_poly_le 100 _ cs (fun _ => le_rfl)

/-- The reference program's certificate: its score is at most
30,056,349,848 = B₀. -/
theorem reference_certified : Certified problem reference 30056349848 1 :=
  certify_of_poly reference [26, 10, 20, 14, 12] reference_valid reference_size fun m => by
    obtain ⟨f, hh, hs, hc⟩ := reference_spec m
    exact ⟨f, hh, by simpa [Lists.polyAt, List.range_succ, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using hs, hc⟩

end BetterBound.Problems.Goldbach
