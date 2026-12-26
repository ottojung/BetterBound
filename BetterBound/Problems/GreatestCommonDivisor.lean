import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.GreatestCommonDivisor.Reference

/-!
# Problem `greatest-common-divisor`: what is the largest number that divides both?

* **Input:** two whole numbers from 0 to 65,535, 16 binary digits each, the
  lowest first, one after the other in a row that register 0 refers to. Every
  other register holds 0.
* **Correct answer:** register 0 holds the largest number that divides both.
* **Distribution:** all pairs of numbers from 0 to 65,535 are equally likely.
* **Reference program:** takes the smaller number away from the larger one
  again and again, one unit at a time
  (`GreatestCommonDivisor/Reference.lean`). It takes at most `17 (a + b) +
  400` steps on the numbers a and b, whose sum has mean 65,535, so its score
  is at most 1,114,495, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.GreatestCommonDivisor

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Fin 65536 × Fin 65536
  init x := init x.1.val x.2.val
  Correct x s := Correct x.1.val x.2.val s
  dist := uniform (Fin 65536 × Fin 65536)
  sizeCap := 10240

/-- The sums of all pairs of numbers below `N`, added up. -/
theorem sum_pairs (N : ℕ) : ∑ x : Fin N × Fin N, (x.1.val + x.2.val) = N * N * (N - 1) := by
  have h : ∑ i : Fin N, i.val = ∑ i ∈ Finset.range N, i := Fin.sum_univ_eq_sum_range (fun i => i) N
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum, h]
  have := Finset.sum_range_id_mul_two N
  nlinarith

/-- The mean of `k (a + b) + c` over all pairs of numbers below `N`. -/
theorem mean_pairs (N k c : ℕ) [NeZero N] :
    ∑' x : Fin N × Fin N, uniform (Fin N × Fin N) x *
      ((k * (x.1.val + x.2.val) + c : ℕ) : ℝ≥0∞) = (((N - 1) * k + c : ℕ) : ℝ≥0∞) := by
  have h : ∑ x : Fin N × Fin N, (k * (x.1.val + x.2.val) + c) = N * N * ((N - 1) * k + c) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pairs, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    ring
  have h0 : ((N * N : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (NeZero.pos N) (NeZero.pos N)).ne'
  simp only [uniform_apply, Fintype.card_prod, Fintype.card_fin]
  rw [ENNReal.tsum_mul_left, tsum_fintype, ← Nat.cast_sum, h, Nat.cast_mul (N * N), ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), one_mul]

/-- If every run on the numbers a and b halts correctly within `k (a + b) + c`
steps, the program's score is at most `65,535 k + c`. -/
theorem certify_of_linear (p : Scheme.Program) (k c : ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ a b, a < 65536 → b < 65536 → ∃ f, (run p.code f (init a b)).status = .halted ∧
      (run p.code f (init a b)).steps ≤ k * (a + b) + c ∧ Correct a b (run p.code f (init a b))) :
    Certified problem p (65535 * k + c) 1 := by
  refine certify_of_bound problem p (fun x => ((k * (x.1.val + x.2.val) + c : ℕ) : ℝ≥0∞)) _ 1
    hvalid hsize trivial (fun x => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h x.1.val x.2.val x.1.isLt x.2.isLt
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    exact (mean_pairs 65536 k c).le

/-- The reference program's certificate: its score is at most 1,114,495 = B₀. -/
theorem reference_certified : Certified problem reference 1114495 1 :=
  certify_of_linear reference 17 400 reference_valid reference_size reference_spec

/-- What the site says about the problem. -/
def entry : Entry where
  id := "greatest-common-divisor"
  title := "What is the largest number that divides both?"
  summary := "The program takes two whole numbers from 0 to 65,535 and returns the \
    largest whole number that divides both. If one of them is 0, that is the other \
    one. The input is a vector of 32 bits: the first number, then the second, 16 bits \
    each with the least significant bit first. All pairs of numbers are equally \
    likely."
  budget := 2000000
  sample := .bits "00110000 00000000 01001000 00000000"

theorem oneAnswer : OneAnswer problem :=
  .unique (q := fun x g => g ∣ x.1.val ∧ g ∣ x.2.val ∧ ∀ d, d ∣ x.1.val → d ∣ x.2.val → d ∣ g)
    (fun _ _ ⟨g, h1, h2, h3, e⟩ => ⟨g, ⟨h1, h2, h3⟩, e⟩)
    fun _ _ _ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ => Nat.dvd_antisymm (k3 _ h1 h2) (h3 _ k1 k2)

end BetterBound.Problems.GreatestCommonDivisor
