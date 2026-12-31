import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Chebyshev

namespace BetterBound.PiDigits
open Nat Finset

/-! ## Partial fractions -/

/-- `P(t) / (t (t + 1) ... (t + n))` as a sum of simple fractions. -/
theorem partial_fractions (n : ℕ) (P : Polynomial ℝ) (hP : P.degree < (n + 1 : ℕ)) (t : ℝ) (ht : 0 < t) :
    P.eval t / ∏ i ∈ range (n + 1), (t + i) =
      ∑ i ∈ range (n + 1), (-1) ^ i * P.eval (-(i : ℝ)) / (i ! * (n - i)!) / (t + i) := by
  have hinj : Set.InjOn (fun i : ℕ => -(i : ℝ)) (range (n + 1)) := by
    intro a _ b _ h; simpa using h
  have hne : ∀ i ∈ range (n + 1), t ≠ -(i : ℝ) := by
    intro i _ h; have : (0 : ℝ) ≤ i := by positivity
    linarith
  have h1 := Lagrange.eq_interpolate (f := P) hinj (by simpa using hP)
  have h2 := Lagrange.eval_interpolate_not_at_node (v := fun i : ℕ => -(i : ℝ)) (fun i => P.eval (-(i : ℝ))) hne
  rw [← h1, Lagrange.eval_nodal] at h2
  simp only [sub_neg_eq_add] at h2
  have hprod : ∏ i ∈ range (n + 1), (t + i) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ => ?_
    positivity
  rw [h2, mul_div_cancel_left₀ _ hprod]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  have hw : ∀ n, i ≤ n → ∏ j ∈ (range (n + 1)).erase i, (-(i : ℝ) - -(j : ℝ)) = (-1) ^ i * (i ! * (n - i)!) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [range_add_one, erase_insert (by simp), Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
      have : ∀ k ≤ i, (∏ j ∈ range k, (-(i : ℝ) - -(j : ℝ))) * (i - k)! = (-1) ^ k * i ! := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          intro hk
          have := ih (by omega)
          rw [show i - k = (i - (k + 1)) + 1 by omega, Nat.factorial_succ] at this
          have e : (((i - (k + 1) : ℕ) + 1 : ℕ) : ℝ) = i - k := by
            rw [show i - (k + 1) + 1 = i - k by omega, Nat.cast_sub (by omega)]
          rw [Nat.cast_mul, e] at this
          rw [prod_range_succ, pow_succ]
          linear_combination (-1 : ℝ) * this
      simpa using this i le_rfl
    | succ n hn ih =>
      rw [range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp), ih,
        show n + 1 - i = n - i + 1 by omega, Nat.factorial_succ]
      have : (((n - i : ℕ) + 1 : ℕ) : ℝ) = n + 1 - i := by push_cast [Nat.cast_sub hn]; ring
      rw [Nat.cast_mul, this]; push_cast; ring
  rw [Lagrange.nodalWeight, prod_inv_distrib, hw n hi]
  have h3 : ((-1 : ℝ) ^ i)⁻¹ = (-1) ^ i := by
    rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> norm_num
  rw [mul_inv, h3]
  have : (t + i) ≠ 0 := by positivity
  field_simp

/-! ## A series between the integers and π² -/

/-- The numerator (t - 1) (t - 2) ... (t - n). -/
noncomputable def up (n : ℕ) : Polynomial ℝ := ∏ l ∈ range n, (Polynomial.X - Polynomial.C ((l : ℝ) + 1))

/-- The terms of the series, for t = 1, 2, 3, ... -/
noncomputable def term (n t : ℕ) : ℝ :=
  (∑ i ∈ range (n + 1), (-1) ^ (n + i) * (n.choose i * (n + i).choose n : ℕ) / ((t : ℝ) + i)) *
    ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j : ℕ) / ((t : ℝ) + j)

theorem prod_up (n t : ℕ) :
    ∏ i ∈ range (n + 1), ((t : ℝ) + i) = t * n ! * (t + n).choose n := by
  have h : ∏ i ∈ range (n + 1), (t + i) = t * n ! * (t + n).choose n := by
    rw [prod_range_succ', mul_assoc, ← Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.ascFactorial_eq_prod_range, add_zero, mul_comm]
    congr 1
    exact prod_congr rfl fun i _ => by ring
  exact_mod_cast h

/-- The terms in a closed form. In particular they are never negative. -/
theorem term_eq (n t : ℕ) (ht : 0 < t) :
    term n t = (t - 1).choose n / ((t : ℝ) ^ 2 * (t + n).choose n ^ 2) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hc : (0 : ℝ) < (t + n).choose n := by exact_mod_cast Nat.choose_pos (by omega)
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have h1 := partial_fractions n (up n) (by
    rw [up, Polynomial.degree_prod]
    simp only [Polynomial.degree_X_sub_C]
    simp; exact_mod_cast Nat.lt_succ_self n) t ht'
  have h2 := partial_fractions n (Polynomial.C (n ! : ℝ)) (by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    exact_mod_cast Nat.succ_pos n) t ht'
  have e1 : ∑ i ∈ range (n + 1), (-1) ^ (n + i) * (n.choose i * (n + i).choose n : ℕ) / ((t : ℝ) + i) =
      ∑ i ∈ range (n + 1), (-1) ^ i * (up n).eval (-(i : ℝ)) /
        (i ! * (n - i)!) / (t + i) := by
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    congr 1
    have h3 : (up n).eval (-(i : ℝ)) =
        (-1) ^ n * (n ! * (n + i).choose n) := by
      rw [up, Polynomial.eval_prod]
      have : ∏ l ∈ range n, ((i + 1 + l : ℕ) : ℝ) = n ! * (n + i).choose n := by
        have := Nat.ascFactorial_eq_factorial_mul_choose i n
        rw [Nat.ascFactorial_eq_prod_range] at this
        rw [Nat.add_comm n i]
        exact_mod_cast this
      rw [← this]
      have : (-1 : ℝ) ^ n = ∏ l ∈ range n, (-1 : ℝ) := by simp
      rw [this, ← prod_mul_distrib]
      refine prod_congr rfl fun l _ => ?_
      simp; ring
    rw [h3]
    have h4 : ((n.choose i : ℕ) : ℝ) * (i ! * (n - i)!) = n ! := by
      have := Nat.choose_mul_factorial_mul_factorial hi
      rw [mul_assoc] at this
      exact_mod_cast this
    have : (i ! : ℝ) * (n - i)! ≠ 0 := by positivity
    rw [eq_div_iff this, ← h4]
    push_cast; ring
  have e2 : ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j : ℕ) / ((t : ℝ) + j) =
      ∑ j ∈ range (n + 1), (-1) ^ j * (Polynomial.C (n ! : ℝ)).eval (-(j : ℝ)) / (j ! * (n - j)!) / (t + j) := by
    refine sum_congr rfl fun j hj => ?_
    have hj : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    congr 1
    have h4 : ((n.choose j : ℕ) : ℝ) * (j ! * (n - j)!) = n ! := by
      have := Nat.choose_mul_factorial_mul_factorial hj
      rw [mul_assoc] at this
      exact_mod_cast this
    have : (j ! : ℝ) * (n - j)! ≠ 0 := by positivity
    rw [eq_div_iff this, Polynomial.eval_C, ← h4]
    ring
  rw [term, e1, e2, ← h1, ← h2, prod_up n t, up, Polynomial.eval_prod, Polynomial.eval_C]
  have h5 : ∏ l ∈ range n, Polynomial.eval (t : ℝ) ((Polynomial.X : Polynomial ℝ) - Polynomial.C ((l : ℝ) + 1)) = n ! * (t - 1).choose n := by
    have := Nat.descFactorial_eq_factorial_mul_choose (t - 1) n
    rw [Nat.descFactorial_eq_prod_range] at this
    have h6 : ((∏ l ∈ range n, (t - 1 - l) : ℕ) : ℝ) = n ! * (t - 1).choose n := by exact_mod_cast this
    rw [← h6]
    by_cases hn : n ≤ t - 1
    · push_cast
      refine prod_congr rfl fun l hl => ?_
      have := mem_range.mp hl
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp; ring
    · rw [prod_eq_zero (i := t - 1) (mem_range.mpr (by omega)) (by
        simp [Nat.cast_sub (show 1 ≤ t from ht)]), prod_eq_zero (i := t - 1) (mem_range.mpr (by omega)) (by omega)]
      simp
  rw [h5]
  field_simp

end BetterBound.PiDigits
