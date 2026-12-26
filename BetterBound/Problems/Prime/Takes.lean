import BetterBound.Problems.Prime.Reference
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# How often `prime` takes a number away

For a number d it is n / d times, and 1/2 + 1/3 + ... + 1/n is at most the natural
logarithm of n.
-/

namespace BetterBound.Problems.Prime

theorem takes_le_log (n k : ℕ) : ∀ d : ℕ, 2 ≤ d →
    (takes n d k : ℝ) ≤ n * (Real.log (d + k - 1) - Real.log (d - 1)) := by
  induction k with
  | zero => intro d _; simp [takes]
  | succ k ih =>
    intro d hd
    have hd : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 := ih (d + 1) (by omega)
    have h2 : 1 / (d : ℝ) ≤ Real.log d - Real.log (d - 1) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      refine le_of_eq_of_le ?_ (Real.one_sub_inv_le_log_of_pos (by
        exact div_pos (by linarith) (by linarith)))
      field_simp; ring
    have h3 : ((n / d : ℕ) : ℝ) ≤ n * (Real.log d - Real.log (d - 1)) :=
      le_trans (Nat.cast_div_le.trans_eq (div_eq_mul_one_div _ _)) (by gcongr)
    simp only [takes]
    push_cast at h1 ⊢
    rw [add_sub_cancel_right, show (d : ℝ) + 1 + k - 1 = d + (k + 1) - 1 by ring] at h1
    linarith

/-- 7/10 is a little more than the natural logarithm of 2. -/
theorem takes_le (n : ℕ) : 10 * takes n 2 (n - 2) ≤ 7 * (n * (n.log2 + 1)) := by
  by_cases h : n < 2
  · rw [show n - 2 = 0 by omega]; simp [takes]
  have h1 := takes_le_log n (n - 2) 2 (le_refl 2)
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_lt h
  have h2 : Real.log ((2 : ℕ) + (n - 2 : ℕ) - 1) ≤ (n.log2 + 1) * (7 / 10) := by
    calc _ ≤ Real.log (2 ^ (n.log2 + 1)) := by
          refine Real.log_le_log ?_ ?_ <;> rw [Nat.cast_sub (by omega)] <;> push_cast
          · linarith
          · have : (n : ℝ) < 2 ^ (n.log2 + 1) := by exact_mod_cast n.lt_log2_self
            linarith
      _ = (n.log2 + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ _ := by gcongr; linarith [Real.log_two_lt_d9]
  have h3 : Real.log (((2 : ℕ) : ℝ) - 1) = 0 := by norm_num
  rw [h3, sub_zero] at h1
  have h4 : (takes n 2 (n - 2) : ℝ) ≤ n * ((n.log2 + 1) * (7 / 10)) := h1.trans (by gcongr)
  have h5 : (10 * takes n 2 (n - 2) : ℝ) ≤ 7 * (n * (n.log2 + 1)) := by linarith
  exact_mod_cast h5

/-- Ten times what the program costs on a number `n` with logarithm at most `l`. -/
theorem cost_le {n l : ℕ} (hl : n.log2 ≤ l) : 10 * cost n ≤ n * (270 + l * (114 + l * 14)) := by
  have := Nat.mul_le_mul_right (perTake n) (takes_le n)
  calc 10 * cost n = 10 * (n * perTry n) + 10 * takes n 2 (n - 2) * perTake n := by
        rw [cost]; ring
    _ ≤ 10 * (n * perTry n) + 7 * (n * (n.log2 + 1)) * perTake n := by gcongr
    _ ≤ 10 * (n * (20 + 3 * l)) + 7 * (n * (l + 1)) * (10 + 2 * l) := by
        rw [perTry, perTake]; gcongr
    _ = _ := by ring

end BetterBound.Problems.Prime
