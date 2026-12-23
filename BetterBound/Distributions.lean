import BetterBound.Semantics
import Mathlib.Data.Fintype.Vector
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Reusable distributions and score lemmas

* `BitStrings.d1` is the distribution D₁ of the conformance cases on bit strings:
  a string of length n has probability 1/2^(2n+1). Its length is n with
  probability 1/2^(n+1), and all strings of one length are equally likely.
* Lemmas that turn a bound on running time into a bound on the score.
-/

open scoped ENNReal

namespace BetterBound

/-! ## From time bounds to score bounds -/

/-- A pointwise bound on running time gives a bound on the score. -/
theorem Problem.score_le_of_time_le (P : Problem) (p : Program) (g : P.Input → ℝ≥0∞)
    (h : ∀ x, time p (P.init x) ≤ g x) : P.score p ≤ ∑' x, P.dist x * g x :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul_left' (h x) _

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
        ENNReal.tsum_le_tsum fun l => mul_le_mul_left' (h l) _
    _ = ∑' n : ℕ, 2⁻¹ ^ (n + 1) * ((a : ℝ≥0∞) * n + b) :=
        expect_length (fun n => (a : ℝ≥0∞) * n + b)
    _ = a * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * n + b * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
        congr 1; funext n; ring
    _ = a + b := by rw [expect_length_id, tsum_inv_two_pow_succ, mul_one, mul_one]

end BitStrings

end BetterBound
