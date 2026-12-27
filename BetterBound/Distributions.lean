import Mathlib.Data.Fintype.Vector
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# How likely each input is

* `Lists.geomUniform α m` is a distribution on lists of any finite type `α`
  whose lengths have mean `m`: each length is `m/(m+1)` times as likely as the
  one before it, and all lists of one length are equally likely.
* `Nats.geom m` is a distribution on whole numbers with mean `m`: n has the
  probability `Lists.lengthMass m n`, so each number is `m/(m+1)` times as
  likely as the one before it.
* `Sized.geomUniform T m` is a distribution on inputs of every size: the size n
  has the probability `Lists.lengthMass m n`, and all inputs `T n` of that size
  are equally likely. Grids and maps are of this kind.
* `uniform α` makes all inputs of a finite type equally likely.
-/

open scoped ENNReal

namespace BetterBound

/-! ## Lists of a finite type -/

namespace Lists

variable (α : Type) [Fintype α] [Nonempty α]

/-- Lists, grouped by length. -/
def sigmaEquiv : (Σ n, List.Vector α n) ≃ List α where
  toFun v := v.2.toList
  invFun l := ⟨l.length, ⟨l, rfl⟩⟩
  left_inv := by
    rintro ⟨n, ⟨l, rfl⟩⟩
    rfl
  right_inv l := rfl

theorem tsum_by_length (f : List α → ℝ≥0∞) :
    ∑' l, f l = ∑' n, ∑ v : List.Vector α n, f v.toList := by
  rw [← (sigmaEquiv α).tsum_eq, ENNReal.tsum_sigma']
  congr 1
  funext n
  rw [tsum_fintype]
  rfl

theorem tsum_length (f : ℕ → ℝ≥0∞) :
    ∑' l : List α, f l.length = ∑' n, (Fintype.card α : ℝ≥0∞) ^ n * f n := by
  rw [tsum_by_length]
  congr 1
  funext n
  simp [Finset.sum_const, Finset.card_univ, card_vector, nsmul_eq_mul]

/-- The probability that a list has length n when lengths have mean `m`:
`(1/(m+1)) · (m/(m+1))^n`. Each length is `m/(m+1)` times as likely as the one
before it. -/
noncomputable def lengthMass (m n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * ((m : ℝ) / (m + 1)) ^ n)

theorem two_mul_choose_two (n : ℕ) : 2 * (n + 2).choose 2 = n * n + 3 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.mul_add, ih]
    ring

/-- Under `lengthMass m`, the mean of `a n² + b n + c` is `a m (2m + 1) + b m + c`. -/
theorem expect_poly (m a b c : ℕ) :
    ∑' n, lengthMass m n * ((a : ℝ≥0∞) * n * n + b * n + c) =
      ((a * (m * (2 * m + 1)) + b * m + c : ℕ) : ℝ≥0∞) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hm' : (m + 1 : ℝ) ≠ 0 := ne_of_gt hm
  have hr0 : 0 ≤ (m : ℝ) / (m + 1) := by positivity
  have hr1 : (m : ℝ) / (m + 1) < 1 := by rw [div_lt_one hm]; linarith
  have hr : ‖(m : ℝ) / (m + 1)‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hG := hasSum_geometric_of_lt_one hr0 hr1
  have hN := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hC := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have hS := (((((hC.mul_left 2).sub (hN.mul_left 3)).sub (hG.mul_left 2)).mul_left (a : ℝ)).add
    ((hN.mul_left (b : ℝ)).add (hG.mul_left (c : ℝ)))).mul_left (m + 1 : ℝ)⁻¹
  have hw : ∀ n : ℕ, 0 ≤ (m + 1 : ℝ)⁻¹ * ((m : ℝ) / (m + 1)) ^ n :=
    fun n => mul_nonneg (by positivity) (pow_nonneg hr0 n)
  have hpoly : ∀ n : ℕ, (m + 1 : ℝ)⁻¹ * (a * (2 * (((n + 2).choose 2 : ℕ) * ((m : ℝ) / (m + 1)) ^ n) -
        3 * (n * ((m : ℝ) / (m + 1)) ^ n) - 2 * ((m : ℝ) / (m + 1)) ^ n) +
        (b * (n * ((m : ℝ) / (m + 1)) ^ n) + c * ((m : ℝ) / (m + 1)) ^ n)) =
      ((m + 1 : ℝ)⁻¹ * ((m : ℝ) / (m + 1)) ^ n) * ((a * n * n + b * n + c : ℕ) : ℝ) := by
    intro n
    have h2 : (2 : ℝ) * (((n + 2).choose 2 : ℕ) : ℝ) = n * n + 3 * n + 2 := by
      exact_mod_cast two_mul_choose_two n
    have hc : (((n + 2).choose 2 : ℕ) : ℝ) = (n * n + 3 * n + 2) / 2 := by linarith
    rw [hc]
    push_cast
    ring
  have hterm : ∀ n : ℕ, lengthMass m n * ((a : ℝ≥0∞) * n * n + b * n + c) =
      ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * (a * (2 * (((n + 2).choose 2 : ℕ) * ((m : ℝ) / (m + 1)) ^ n) -
        3 * (n * ((m : ℝ) / (m + 1)) ^ n) - 2 * ((m : ℝ) / (m + 1)) ^ n) +
        (b * (n * ((m : ℝ) / (m + 1)) ^ n) + c * ((m : ℝ) / (m + 1)) ^ n))) := by
    intro n
    rw [hpoly, ENNReal.ofReal_mul (hw n), ENNReal.ofReal_natCast, lengthMass]
    norm_cast
  have hnn : ∀ n : ℕ, 0 ≤ (m + 1 : ℝ)⁻¹ * (a * (2 * (((n + 2).choose 2 : ℕ) * ((m : ℝ) / (m + 1)) ^ n) -
        3 * (n * ((m : ℝ) / (m + 1)) ^ n) - 2 * ((m : ℝ) / (m + 1)) ^ n) +
        (b * (n * ((m : ℝ) / (m + 1)) ^ n) + c * ((m : ℝ) / (m + 1)) ^ n)) := by
    intro n
    rw [hpoly]
    exact mul_nonneg (hw n) (Nat.cast_nonneg _)
  have h1r : 1 - (m : ℝ) / (m + 1) = (m + 1 : ℝ)⁻¹ := by
    field_simp
    try ring
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg hnn hS.summable, hS.tsum_eq,
    ← ENNReal.ofReal_natCast]
  congr 1
  rw [h1r]
  push_cast
  first | (field_simp; ring) | field_simp | ring

theorem tsum_lengthMass (m : ℕ) : ∑' n, lengthMass m n = 1 := by
  have h := expect_poly m 0 0 1
  simpa using h

/-- The probability of one particular list of length n when lengths have mean
`m`: its length's probability, shared equally by the lists of that length. -/
noncomputable def mass (m n : ℕ) : ℝ≥0∞ := lengthMass m n * (Fintype.card α : ℝ≥0∞)⁻¹ ^ n

theorem card_pow_mul_mass (m n : ℕ) :
    (Fintype.card α : ℝ≥0∞) ^ n * mass α m n = lengthMass m n := by
  have hk0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hkt : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [mass, ← mul_assoc, mul_comm ((Fintype.card α : ℝ≥0∞) ^ n), mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel hk0 hkt, one_pow, mul_one]

theorem tsum_mass (m : ℕ) : ∑' l : List α, mass α m l.length = 1 := by
  rw [tsum_length]
  simp only [card_pow_mul_mass, tsum_lengthMass]

/-- Lists whose length has mean `m` (`lengthMass`), with each element drawn
uniformly at random. -/
noncomputable def geomUniform (m : ℕ) : PMF (List α) :=
  ⟨fun l => mass α m l.length, by
    have := ENNReal.summable.hasSum (f := fun l : List α => mass α m l.length)
    rwa [tsum_mass] at this⟩

@[simp] theorem geomUniform_apply (m : ℕ) (l : List α) :
    geomUniform α m l = mass α m l.length := rfl

theorem expect_length (m : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' l, geomUniform α m l * f l.length = ∑' n, lengthMass m n * f n := by
  simp only [geomUniform_apply]
  rw [tsum_length α (fun n => mass α m n * f n)]
  congr 1
  funext n
  rw [← mul_assoc, card_pow_mul_mass]

end Lists

/-! ## Whole numbers -/

namespace Nats

/-- Whole numbers with mean `m`: n has probability `(1/(m+1)) · (m/(m+1))^n`. -/
noncomputable def geom (m : ℕ) : PMF ℕ :=
  ⟨fun n => Lists.lengthMass m n, by
    have := ENNReal.summable.hasSum (f := fun n => Lists.lengthMass m n)
    rwa [Lists.tsum_lengthMass] at this⟩

@[simp] theorem geom_apply (m n : ℕ) : geom m n = Lists.lengthMass m n := rfl

end Nats

/-! ## Finitely many inputs -/

/-- Every element of a finite type is equally likely. -/
noncomputable def uniform (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _))

theorem uniform_apply (α : Type) [Fintype α] [Nonempty α] (x : α) :
    uniform α x = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

/-! ## Inputs of every size -/

namespace Sized

variable (T : ℕ → Type) [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]

/-- The probability of one input of size n. -/
noncomputable def mass (m n : ℕ) : ℝ≥0∞ := Lists.lengthMass m n * (Fintype.card (T n) : ℝ≥0∞)⁻¹

theorem card_mul_mass (m n : ℕ) : (Fintype.card (T n) : ℝ≥0∞) * mass T m n = Lists.lengthMass m n := by
  have hk0 : (Fintype.card (T n) : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hkt : (Fintype.card (T n) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [mass, mul_comm (Lists.lengthMass m n), ← mul_assoc, ENNReal.mul_inv_cancel hk0 hkt, one_mul]

theorem tsum_size (m : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' x : (Σ n, T n), mass T m x.1 * f x.1 = ∑' n, Lists.lengthMass m n * f n := by
  rw [ENNReal.tsum_sigma']
  congr 1
  funext n
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, card_mul_mass]

/-- Inputs of every size: the size n has probability `Lists.lengthMass m n`,
and all inputs of that size are equally likely. -/
noncomputable def geomUniform (m : ℕ) : PMF (Σ n, T n) :=
  ⟨fun x => mass T m x.1, by
    have := ENNReal.summable.hasSum (f := fun x : (Σ n, T n) => mass T m x.1)
    have h := tsum_size T m (fun _ => 1)
    simp only [mul_one] at h
    rwa [h, Lists.tsum_lengthMass] at this⟩

@[simp] theorem geomUniform_apply (m : ℕ) (x : Σ n, T n) : geomUniform T m x = mass T m x.1 := rfl

end Sized

end BetterBound
