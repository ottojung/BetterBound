import BetterBound.Semantics
import Mathlib.Data.Fintype.Vector
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Reusable distributions and score lemmas

* `BitStrings.d1` is the distribution D₁ of the conformance cases on bit strings:
  a string of length n has probability 1/2^(2n+1). Its length is n with
  probability 1/2^(n+1), and all strings of one length are equally likely.
* `Lists.geomUniform α m` is a distribution on lists of any finite type `α`
  whose lengths have mean `m`: each length is `m/(m+1)` times as likely as the
  one before it, and all lists of one length are equally likely.
* Lemmas that turn a bound on running time into a bound on the score.
-/

open scoped ENNReal

namespace BetterBound

/-! ## From time bounds to score bounds -/

/-- A pointwise bound on running time gives a bound on the score. -/
theorem Problem.score_le_of_time_le (P : Problem) (p : Program) (g : P.Input → ℝ≥0∞)
    (h : ∀ x, time p (P.init x) ≤ g x) : P.score p ≤ ∑' x, P.dist x * g x :=
  ENNReal.tsum_le_tsum fun x => by gcongr; exact h x

/-! ## Sums over bit strings, grouped by length -/

namespace BitStrings

/-- Bit strings, grouped by length. -/
def sigmaEquiv : (Σ n, List.Vector Bool n) ≃ List Bool where
  toFun v := v.2.toList
  invFun l := ⟨l.length, ⟨l, rfl⟩⟩
  left_inv := by
    rintro ⟨n, ⟨l, rfl⟩⟩
    rfl
  right_inv l := rfl

/-- A sum over all bit strings is a sum over lengths of the sum over strings of
that length. -/
theorem tsum_by_length (f : List Bool → ℝ≥0∞) :
    ∑' l, f l = ∑' n, ∑ v : List.Vector Bool n, f v.toList := by
  rw [← sigmaEquiv.tsum_eq, ENNReal.tsum_sigma']
  congr 1
  funext n
  rw [tsum_fintype]
  rfl

/-- Sums over strings of a function of the length only. -/
theorem tsum_length (f : ℕ → ℝ≥0∞) :
    ∑' l : List Bool, f l.length = ∑' n, 2 ^ n * f n := by
  rw [tsum_by_length]
  congr 1
  funext n
  simp [Finset.sum_const, Finset.card_univ, card_vector, nsmul_eq_mul]

/-- The probability D₁ gives a string of length n. -/
noncomputable def mass (n : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (2 * n + 1)

theorem two_pow_mul_mass (n : ℕ) : 2 ^ n * mass n = 2⁻¹ ^ (n + 1) := by
  have h : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  rw [mass, show 2 * n + 1 = n + (n + 1) by ring, pow_add (2⁻¹ : ℝ≥0∞) n (n + 1),
    ← mul_assoc, h, one_mul]

theorem tsum_inv_two_pow_succ : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
  simp only [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem tsum_mass : ∑' l : List Bool, mass l.length = 1 := by
  rw [tsum_length]
  simp only [two_pow_mul_mass, tsum_inv_two_pow_succ]

/-- The distribution D₁ on bit strings. -/
noncomputable def d1 : PMF (List Bool) :=
  ⟨fun l => mass l.length, by
    have := ENNReal.summable.hasSum (f := fun l : List Bool => mass l.length)
    rwa [tsum_mass] at this⟩

@[simp] theorem d1_apply (l : List Bool) : d1 l = mass l.length := rfl

/-- The expected value under D₁ of a function of the length. -/
theorem expect_length (f : ℕ → ℝ≥0∞) :
    ∑' l, d1 l * f l.length = ∑' n, 2⁻¹ ^ (n + 1) * f n := by
  simp only [d1_apply]
  rw [tsum_length (fun n => mass n * f n)]
  congr 1
  funext n
  rw [← mul_assoc, two_pow_mul_mass]

/-- The expected length under D₁ is 1. -/
theorem expect_length_id : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * n = 1 := by
  have hr : ‖(2⁻¹ : ℝ)‖ < 1 := by norm_num
  have hreal : ∑' n : ℕ, (n : ℝ) * 2⁻¹ ^ n = 2 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one hr]; norm_num
  have hsum : Summable fun n : ℕ => (n : ℝ) * 2⁻¹ ^ n :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * 2⁻¹ ^ n := fun n => by positivity
  have key : ∑' n : ℕ, (n : ℝ≥0∞) * 2⁻¹ ^ n = 2 := by
    calc ∑' n : ℕ, (n : ℝ≥0∞) * 2⁻¹ ^ n
        = ∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * 2⁻¹ ^ n) := by
          congr 1
          funext n
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, hreal]
      _ = 2 := ENNReal.ofReal_ofNat 2
  calc ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * n
      = ∑' n : ℕ, 2⁻¹ * ((n : ℝ≥0∞) * 2⁻¹ ^ n) := by
        congr 1; funext n; rw [pow_succ]; ring
    _ = 2⁻¹ * 2 := by rw [ENNReal.tsum_mul_left, key]
    _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Under D₁, a cost of at most `a * n + b` on every string of length n gives an
expected cost of at most `a + b`. -/
theorem expect_linear_le (g : List Bool → ℝ≥0∞) (a b : ℕ)
    (h : ∀ l, g l ≤ a * l.length + b) : ∑' l, d1 l * g l ≤ a + b := by
  calc ∑' l, d1 l * g l ≤ ∑' l, d1 l * ((a : ℝ≥0∞) * l.length + b) :=
        ENNReal.tsum_le_tsum fun l => by gcongr; exact h l
    _ = ∑' n : ℕ, 2⁻¹ ^ (n + 1) * ((a : ℝ≥0∞) * n + b) :=
        expect_length (fun n => (a : ℝ≥0∞) * n + b)
    _ = a * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * n + b * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
        congr 1; funext n; ring
    _ = a + b := by rw [expect_length_id, tsum_inv_two_pow_succ, mul_one, mul_one]

end BitStrings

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

/-- Under `geomUniform α m`, a cost of at most `a n² + b n + c` on every list of
length n gives an expected cost of at most `a m (2m + 1) + b m + c`. -/
theorem expect_quadratic_le (m : ℕ) (g : List α → ℝ≥0∞) (a b c : ℕ)
    (h : ∀ l, g l ≤ a * l.length * l.length + b * l.length + c) :
    ∑' l, geomUniform α m l * g l ≤ ((a * (m * (2 * m + 1)) + b * m + c : ℕ) : ℝ≥0∞) := by
  calc ∑' l, geomUniform α m l * g l
      ≤ ∑' l, geomUniform α m l * ((a : ℝ≥0∞) * l.length * l.length + b * l.length + c) :=
        ENNReal.tsum_le_tsum fun l => by gcongr; exact h l
    _ = ∑' n : ℕ, lengthMass m n * ((a : ℝ≥0∞) * n * n + b * n + c) :=
        expect_length α m (fun n => (a : ℝ≥0∞) * n * n + b * n + c)
    _ = _ := expect_poly m a b c

end Lists

end BetterBound
