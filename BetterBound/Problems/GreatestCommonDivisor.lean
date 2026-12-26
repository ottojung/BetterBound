import BetterBound.Entry
import BetterBound.Problems.GreatestCommonDivisor.Average

/-!
# Problem `greatest-common-divisor`: what is the largest number that divides both?

* **Distribution:** all pairs of numbers from 0 to 65,535 are equally likely.
* **Reference program:** takes the smaller number away from the larger one again and again
  (`GreatestCommonDivisor/Reference.lean`). `GreatestCommonDivisor/Average.lean` bounds the
  average number of its rounds.
-/

open scoped ENNReal

namespace BetterBound.Problems.GreatestCommonDivisor

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 65536 × Fin 65536
  args x := args x.1 x.2
  Correct x := Correct x.1 x.2
  dist := uniform (Fin 65536 × Fin 65536)

theorem oneAnswer : problem.OneAnswer := by
  rintro x _ _ ⟨g, rfl, h1, h2, h3⟩ ⟨g', rfl, h4, h5, h6⟩
  rw [Nat.dvd_antisymm (h6 g h1 h2) (h3 g' h4 h5)]

/-- A program that gives right answers within `f a b` steps is certified by the sum of `f`
over all pairs. -/
theorem certify {p : Program} (f : ℕ → ℕ → ℕ) {num den : ℕ} (hvalid : p.valid = true)
    (hsize : p.size ≤ problem.maxSize)
    (h : ∀ a b, a < 65536 → b < 65536 → p.Answers (args a b) fun d n => Correct a b d ∧ n ≤ f a b)
    (hb : 0 < den ∧ (∑ a ∈ Finset.range 65536, ∑ b ∈ Finset.range 65536, f a b) * den ≤
      num * 65536 ^ 2) : Certified problem p num den := by
  refine problem.certify p (fun x => (f x.1 x.2 : ℝ≥0∞)) num den hvalid hsize trivial
    (fun x => (h x.1 x.2 x.1.isLt x.2.isLt).mono fun d n ⟨h1, h2⟩ => ⟨h1, by exact_mod_cast h2⟩) ?_
  have hN : ((Fintype.card (Fin 65536 × Fin 65536) : ℕ) : ℝ≥0∞) = (65536 ^ 2 : ℕ) := by
    rw [Fintype.card_prod, Fintype.card_fin]; norm_num
  have h0 : ((65536 ^ 2 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
  show ∑' x : Fin 65536 × Fin 65536, uniform (Fin 65536 × Fin 65536) x * (f x.1 x.2 : ℝ≥0∞) ≤ _
  simp only [uniform_apply, hN]
  rw [ENNReal.tsum_mul_left, tsum_fintype, ← Nat.cast_sum, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun (a : Fin 65536) _ =>
      Fin.sum_univ_eq_sum_range (fun b => f a b) 65536,
    Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range 65536, f a b) 65536,
    ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _),
    ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hb.1.ne')) (.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hb.2

/-- The reference program takes at most 3,650 steps on average. -/
theorem reference_certified : Certified problem reference 3650 1 :=
  certify cost (by decide +kernel) (by decide +kernel)
    (fun a b _ _ => (spec a b).mono fun _ _ ⟨h1, h2⟩ => ⟨h1, h2.le⟩)
    ⟨one_pos, by rw [mul_one]; exact sum_cost⟩

/-- What the site says about the problem. -/
def entry : Entry where
  id := "greatest-common-divisor"
  title := "What is the largest number that divides both?"
  summary := "The program takes two whole numbers from 0 to 65,535. It returns the largest \
    whole number that divides both. If one of them is 0, that is the other one. All pairs of \
    numbers are equally likely."
  budget := 2000000
  sample := [.int 12, .int 18]

end BetterBound.Problems.GreatestCommonDivisor
