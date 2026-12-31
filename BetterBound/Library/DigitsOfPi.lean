import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# How close a fraction can come to π

A program that computes digits of π works with a number a little below π. If a long row of 9s
follows a digit, such a number can show the wrong digit, and nobody knows how long such rows can
be. `pi_far` gives a limit: a fraction with n digits after the point is never closer to π than
1/10^(45 n + 720). So that many digits always tell.

The proof is Roger Apéry's for π²/6, in the form of a series. For every n,

    the sum over t = 1, 2, 3, ... of C(t-1, n) / (t² C(t+n, n)²)

is A π²/6 - B with whole numbers A and B, after it is multiplied with the square of the least common
multiple of 1, ..., n. It is not zero, and it is so small that π²/6 cannot be very close to a
fraction with a small denominator.

A better limit makes a better proof for `digit-of-pi`. For large n, Zeilberger and Zudilin (2020)
come down to about 7.1 n digits. A preprint by Moor and Rieck (November 2026, arXiv 2611.37544)
says that 6.0455 n are enough for every n from 1 on.
-/

namespace BetterBound.PiDigits
open Nat Finset

/-! ## The least common multiple of 1, ..., n -/

/-- One term of the binomial theorem. -/
theorem choose_mul_le (a b x y : ℕ) : (a + b).choose a * (x ^ a * y ^ b) ≤ (x + y) ^ (a + b) := by
  rw [add_pow]
  have := single_le_sum (f := fun m => x ^ m * y ^ (a + b - m) * (a + b).choose m)
    (fun i _ => Nat.zero_le _) (mem_range.mpr (show a < a + b + 1 by omega))
  rw [mul_comm]
  simpa using this

theorem choose_term (a b x y : ℕ) : (a + b)! * (x ^ a * y ^ b) ≤ a ! * b ! * (x + y) ^ (a + b) := by
  have h2 : (a + b)! = (a + b).choose a * (a ! * b !) := by
    have := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega)
    rw [Nat.add_sub_cancel_left] at this
    rw [← this, mul_assoc]
  rw [h2]
  calc _ = a ! * b ! * ((a + b).choose a * (x ^ a * y ^ b)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (choose_mul_le a b x y)

/-- Because 1/2 + 1/3 + 1/7 + 1/43 + 1/1806 = 1, every number y from 1 to 1805 is more than
y/2 + y/3 + y/7 + y/43 + y/1806, each rounded down. (The idea is Denis Hanson's, 1972.) -/
theorem lcm_dvd (n : ℕ) : lcmUpto n * ((n / 2)! * (n / 3)! * (n / 7)! * (n / 43)! * (n / 1806)!) ∣
    lcmUpto (n / 1806) * n ! := by
  have h0 := lcmUpto_ne_zero n
  have h1 := lcmUpto_ne_zero (n / 1806)
  have hf := fun k => Nat.factorial_ne_zero k
  rw [← Nat.factorization_le_iff_dvd (by simp [h0, hf]) (by simp [h1, hf])]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hlog (k : ℕ) (hk : k ≤ n) : p.log k = ∑ i ∈ Ico 1 (p.log n + 1), if p ^ i ≤ k then 1 else 0 := by
    rw [← card_filter]
    have : {i ∈ Ico 1 (p.log n + 1) | p ^ i ≤ k} = Ico 1 (p.log k + 1) := by
      ext i
      simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt h2)⟩
      · rintro ⟨h1, h2⟩
        have h3 : k ≠ 0 := by rintro rfl; simp at h2; omega
        exact ⟨⟨h1, h2.trans_le (Nat.succ_le_succ (Nat.log_mono_right hk))⟩,
          Nat.pow_le_of_le_log h3 (by omega)⟩
    rw [this]; simp
  have hfac (k : ℕ) (hk : k ≤ n) : (k !).factorization p = ∑ i ∈ Ico 1 (p.log n + 1), k / p ^ i :=
    Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_mono_right hk))
  have hd (c : ℕ) : n / c ≤ n := Nat.div_le_self _ _
  rw [Nat.factorization_mul h0 (by simp [hf]), Nat.factorization_mul (by simp [hf]) (hf _),
    Nat.factorization_mul (by simp [hf]) (hf _), Nat.factorization_mul (by simp [hf]) (hf _),
    Nat.factorization_mul (hf _) (hf _), Nat.factorization_mul h1 (hf _)]
  simp only [add_apply, Nat.factorization_lcmUpto _ hp, hfac _ (hd _), hfac _ le_rfl]
  rw [hlog _ (hd 1806)]
  conv_lhs => enter [1]; rw [hlog n le_rfl]
  simp only [← sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hq : 0 < p ^ i := Nat.pow_pos hp.pos
  have e (c : ℕ) : n / c / p ^ i = n / p ^ i / c := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have h2 : p ^ i ≤ n ↔ 1 ≤ n / p ^ i := by rw [Nat.le_div_iff_mul_le hq, one_mul]
  have h3 : p ^ i ≤ n / 1806 ↔ 1806 ≤ n / p ^ i := by
    rw [Nat.le_div_iff_mul_le hq, Nat.le_div_iff_mul_le (by norm_num), mul_comm]
  simp only [e, h2, h3]
  generalize n / p ^ i = y
  split <;> split <;> omega

/-- The least common multiple of 1, …, n is below about 2.96^n. -/
theorem lcm_le (n : ℕ) (hn : 0 < n) : lcmUpto n ≤ lcmUpto (n / 1806) * n ^ 5 *
    (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 43 ^ (n / 43) * 1806 ^ (n / 1806)) := by
  have h := Nat.le_of_dvd (Nat.mul_pos (lcmUpto_pos _) (Nat.factorial_pos _)) (lcm_dvd n)
  obtain ⟨r, hr, hk⟩ : ∃ r, r ≤ 5 ∧ n = n / 2 + n / 3 + n / 7 + n / 43 + n / 1806 + r :=
    ⟨n - (n / 2 + n / 3 + n / 7 + n / 43 + n / 1806), by omega, by omega⟩
  generalize n / 2 = a at *; generalize n / 3 = b at *; generalize n / 7 = c at *
  generalize n / 43 = d at *; generalize n / 1806 = e at *
  have h1 : n ! ≤ (a + b + c + d + e)! * n ^ 5 := by
    calc n ! = (a + b + c + d + e)! * (a + b + c + d + e + 1).ascFactorial r := by
          rw [Nat.factorial_mul_ascFactorial, ← hk]
      _ ≤ (a + b + c + d + e)! * n ^ r := by
          refine Nat.mul_le_mul_left _ ?_
          have := Nat.ascFactorial_le_pow_add (a + b + c + d + e) r
          rwa [← hk] at this
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hr)
  have h2 : (a + b + c + d + e)! * (903 ^ a * 602 ^ b * 258 ^ c * 42 ^ d) ≤
      a ! * b ! * c ! * d ! * e ! * 1806 ^ (a + b + c + d + e) := by
    have s1 := choose_term a b 903 602
    have s2 := choose_term (a + b) c 1505 258
    have s3 := choose_term (a + b + c) d 1763 42
    have s4 := choose_term (a + b + c + d) e 1805 1
    norm_num at s1 s2 s3 s4
    have p1 : 0 < 1505 ^ (a + b) := by positivity
    have p2 : 0 < 1763 ^ (a + b + c) := by positivity
    have p3 : 0 < 1805 ^ (a + b + c + d) := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p1 p2) p3)
      (show 0 < (a + b)! * (a + b + c)! * (a + b + c + d)! by positivity))
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul s1 s2) s3) s4
    calc _ = _ := by ring
      _ ≤ _ := t
      _ = _ := by ring
  have h3 : 1806 ^ (a + b + c + d + e) = (2 ^ a * 3 ^ b * 7 ^ c * 43 ^ d * 1806 ^ e) *
      (903 ^ a * 602 ^ b * 258 ^ c * 42 ^ d) := by
    rw [pow_add, pow_add, pow_add, pow_add, show (1806 : ℕ) ^ a = 2 ^ a * 903 ^ a by rw [← mul_pow]; norm_num,
      show (1806 : ℕ) ^ b = 3 ^ b * 602 ^ b by rw [← mul_pow]; norm_num,
      show (1806 : ℕ) ^ c = 7 ^ c * 258 ^ c by rw [← mul_pow]; norm_num,
      show (1806 : ℕ) ^ d = 43 ^ d * 42 ^ d by rw [← mul_pow]; norm_num]
    ring
  rw [h3, ← mul_assoc (a ! * b ! * c ! * d ! * e !)] at h2
  have h4 := Nat.le_of_mul_le_mul_right h2 (by positivity)
  have hq : 0 < a ! * b ! * c ! * d ! * e ! := by positivity
  refine Nat.le_of_mul_le_mul_right (h.trans ?_) hq
  calc _ ≤ lcmUpto e * ((a + b + c + d + e)! * n ^ 5) := Nat.mul_le_mul_left _ h1
    _ ≤ lcmUpto e * (a ! * b ! * c ! * d ! * e ! * (2 ^ a * 3 ^ b * 7 ^ c * 43 ^ d * 1806 ^ e) * n ^ 5) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
    _ = _ := by ring

theorem log_ten_gt : 2.3 < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h : Real.exp 2.3 ^ 10 < 10 ^ 10 := by
    rw [← Real.exp_natCast_mul, show ((10 : ℕ) : ℝ) * 2.3 = (23 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    calc _ ≤ (2.7182818286 : ℝ) ^ 23 := by gcongr; exact Real.exp_one_lt_d9.le
      _ < _ := by norm_num
  exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) h

theorem log_ten_lt : Real.log 10 < 2.3031 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h : (10 : ℝ) ^ 33 < Real.exp 2.3031 ^ 33 := by
    rw [← Real.exp_natCast_mul]
    calc (10 : ℝ) ^ 33 < 2.7182818283 ^ 76 := by norm_num
      _ ≤ Real.exp 1 ^ 76 := by gcongr; exact Real.exp_one_gt_d9.le
      _ = Real.exp ((76 : ℕ) * 1) := by rw [Real.exp_natCast_mul]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; norm_num
  exact lt_of_pow_lt_pow_left₀ 33 (by positivity) h

/-- The logarithm of the least common multiple of 1, …, n. -/
theorem log_lcm_le (n : ℕ) (hn : 0 < n) : Real.log (lcmUpto n) ≤
    0.4715 * Real.log 10 * n + 5 * Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (lcmUpto n : ℝ) ≤ lcmUpto (n / 1806) * n ^ 5 *
    (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 43 ^ (n / 43) * 1806 ^ (n / 1806)) := by
    exact_mod_cast lcm_le n hn
  have hl : (0 : ℝ) < lcmUpto (n / 1806) := by exact_mod_cast lcmUpto_pos _
  have h2 := Real.log_le_log (by exact_mod_cast lcmUpto_pos n) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h2
  simp only [Real.log_pow] at h2
  have h3 : Real.log (lcmUpto (n / 1806)) ≤ (Real.log 4 + 4) * (n / 1806 : ℕ) := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]; exact Chebyshev.psi_le_const_mul_self (by positivity)
  have hd (c : ℕ) : ((n / c : ℕ) : ℝ) ≤ n / c := Nat.cast_div_le
  have h4 : Real.log 4 + 4 ≤ 2.35 * Real.log 10 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9, log_ten_gt]
  have h5 : 903 * Real.log 2 + 602 * Real.log 3 + 258 * Real.log 7 + 42 * Real.log 43 +
      Real.log 1806 ≤ 849 * Real.log 10 := by
    have e : ((2 : ℝ) ^ 903 * 3 ^ 602 * 7 ^ 258 * 43 ^ 42 * 1806) ≤ 10 ^ 849 := by
      exact_mod_cast (by decide +kernel : 2 ^ 903 * 3 ^ 602 * 7 ^ 258 * 43 ^ 42 * 1806 ≤ 10 ^ 849)
    have := Real.log_le_log (by positivity) e
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at this
    simp only [Real.log_pow] at this
    exact_mod_cast this
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have l7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have l43 : 0 ≤ Real.log 43 := Real.log_nonneg (by norm_num)
  have l1806 : 0 ≤ Real.log 1806 := Real.log_nonneg (by norm_num)
  have l4 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  have m1 := mul_le_mul_of_nonneg_right (hd 2) l2
  have m2 := mul_le_mul_of_nonneg_right (hd 3) l3
  have m3 := mul_le_mul_of_nonneg_right (hd 7) l7
  have m4 := mul_le_mul_of_nonneg_right (hd 43) l43
  have m5 := mul_le_mul_of_nonneg_right (hd 1806) l1806
  have m6 := mul_le_mul_of_nonneg_left (hd 1806) l4
  have m7 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (n : ℝ) / 1806 by positivity)
  have m8 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ (n : ℝ) / 1806 by positivity)
  have m9 : 0 ≤ Real.log 10 * n := mul_nonneg (Real.log_nonneg (by norm_num)) hn'.le
  push_cast at *
  nlinarith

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

/-! ## How large the terms are -/

/-- Moving t up by one does not help once t is large. -/
theorem ratio_t {m s : ℕ} (h : m * s + (m + 1) ^ 2 ≤ s ^ 2)
    (ih : (s - 1).choose m * 11 ^ m ≤ 3 * (s + m).choose m ^ 2) (hs : m < s) :
    s.choose m * 11 ^ m ≤ 3 * (s + 1 + m).choose m ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hs
  have e1 : (m + d).choose m * (m + d + 1) = (m + d + 1).choose m * (d + 1) := by
    have := Nat.choose_mul_succ_eq (m + d) m
    rwa [show m + d + 1 - m = d + 1 by omega] at this
  have e2 : (m + d + 1 + m).choose m * (m + d + 1 + 1 + m) = (m + d + 1 + 1 + m).choose m * (m + d + 1 + 1) := by
    have := Nat.choose_mul_succ_eq (m + d + 1 + m) m
    rwa [show m + d + 1 + m + 1 = m + d + 1 + 1 + m by omega,
      show m + d + 1 + 1 + m - m = m + d + 1 + 1 by omega] at this
  rw [show m + d + 1 - 1 = m + d by omega] at ih
  generalize (m + d).choose m = a at *
  generalize (m + d + 1).choose m = a' at *
  generalize (m + d + 1 + m).choose m = c at *
  generalize (m + d + 1 + 1 + m).choose m = c' at *
  generalize 11 ^ m = q at *
  have key : (m + d + 1) * (m + d + 1 + 1) ^ 2 ≤ (d + 1) * (m + d + 1 + 1 + m) ^ 2 := by nlinarith
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (d + 1) * (m + d + 1 + 1) ^ 2 by positivity)
  calc (d + 1) * (m + d + 1 + 1) ^ 2 * (a' * q) = (a' * (d + 1)) * q * (m + d + 1 + 1) ^ 2 := by ring
    _ = a * q * ((m + d + 1) * (m + d + 1 + 1) ^ 2) := by rw [← e1]; ring
    _ ≤ 3 * c ^ 2 * ((d + 1) * (m + d + 1 + 1 + m) ^ 2) := Nat.mul_le_mul ih key
    _ = 3 * (d + 1) * (c * (m + d + 1 + 1 + m)) ^ 2 := by ring
    _ = _ := by rw [e2]; ring

/-- Moving m up by one costs a factor of 11 where t is not too large. -/
theorem ratio_m {m t : ℕ} (h : 11 * (m + 1) * (t - (m + 1)) ≤ (t + (m + 1)) ^ 2)
    (ih : (t - 1).choose m * 11 ^ m ≤ 3 * (t + m).choose m ^ 2) (ht : m + 1 < t) :
    (t - 1).choose (m + 1) * 11 ^ (m + 1) ≤ 3 * (t + (m + 1)).choose (m + 1) ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt ht
  have e1 := Nat.choose_succ_right_eq (m + 1 + d + 1 - 1) m
  have e2 := Nat.add_one_mul_choose_eq (m + 1 + d + 1 + m) m
  rw [show m + 1 + d + 1 - 1 - m = d + 1 by omega] at e1
  rw [show m + 1 + d + 1 + m + 1 = m + 1 + d + 1 + (m + 1) by omega] at e2
  rw [show m + 1 + d + 1 - (m + 1) = d + 1 by omega] at h
  generalize (m + 1 + d + 1 - 1).choose m = a at *
  generalize (m + 1 + d + 1 - 1).choose (m + 1) = a' at *
  generalize (m + 1 + d + 1 + m).choose m = c at *
  generalize (m + 1 + d + 1 + (m + 1)).choose (m + 1) = c' at *
  rw [pow_succ]
  generalize 11 ^ m = q at *
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (m + 1) ^ 2 by positivity)
  calc (m + 1) ^ 2 * (a' * (q * 11)) = (a' * (m + 1)) * q * (11 * (m + 1)) := by ring
    _ = a * q * (11 * (m + 1) * (d + 1)) := by rw [e1]; ring
    _ ≤ 3 * c ^ 2 * (m + 1 + d + 1 + (m + 1)) ^ 2 := Nat.mul_le_mul ih h
    _ = 3 * ((m + 1 + d + 1 + (m + 1)) * c) ^ 2 := by ring
    _ = _ := by rw [e2]; ring

theorem ratio_base (t : ℕ) (ht : 0 < t) :
    (t - 1).choose 220 * 11 ^ 220 ≤ 3 * (t + 220).choose 220 ^ 2 := by
  have small : ∀ t < 360, (t - 1).choose 220 * 11 ^ 220 ≤ 3 * (t + 220).choose 220 ^ 2 := by
    intro t h
    have h1 : (List.range 360).all (fun t => decide ((t - 1).descFactorial 220 * 220 ! * 11 ^ 220 ≤
        3 * (t + 220).descFactorial 220 ^ 2)) = true := by decide +kernel
    have h2 := of_decide_eq_true (List.all_eq_true.mp h1 t (List.mem_range.mpr h))
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h2
    have hf := Nat.factorial_pos 220
    generalize 220 ! = f at *
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < f ^ 2 by positivity)
    calc _ = _ := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  by_cases h : t < 360
  · exact small t h
  · have h' : 359 ≤ t := by omega
    clear h
    induction t, h' using Nat.le_induction with
    | base => exact small 359 (by norm_num)
    | succ s hs ih => exact ratio_t (s := s) (by nlinarith) (ih (by omega)) (by omega)

/-- What a term of the series is at most, beside 1/t². -/
theorem ratio (m : ℕ) (hm : 220 ≤ m) : ∀ t, 0 < t →
    (t - 1).choose m * 11 ^ m ≤ 3 * (t + m).choose m ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => exact ratio_base
  | succ m hm ih =>
    intro t
    induction t with
    | zero => intro h; omega
    | succ s ihs =>
      intro _
      by_cases h1 : s + 1 ≤ m + 1
      · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact Nat.zero_le _
      by_cases h2 : 11 * (m + 1) * (s + 1 - (m + 1)) ≤ (s + 1 + (m + 1)) ^ 2
      · exact ratio_m h2 (ih _ (by omega)) (by omega)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (show m < s by omega)
        rw [show m + d + 1 + 1 - (m + 1) = d + 1 by omega] at h2
        have h3 : 1627 * (m + 1) ≤ 1000 * (m + d + 2) := by
          by_contra h4
          push Not at h2 h4
          nlinarith
        refine ratio_t (s := m + d + 1) ?_ (ihs (by omega)) ?_
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
          have h4 : 1627 * (220 + k) + 627 ≤ 1000 * (220 + k + d + 1) := by omega
          have h5 := Nat.mul_le_mul h4 h4
          have h6 := Nat.mul_le_mul_left (220 + k + 1) h4
          zify at h4 ⊢
          have h7 : (0 : ℤ) ≤ (1000 * (220 + k + d + 1) - (1627 * (220 + k) + 627)) *
            (1000 * (220 + k + d + 1) + 627 * (220 + k) - 400) := by
            apply mul_nonneg <;> linarith
          nlinarith
        · by_contra h5
          have : d + 1 ≤ 1 := by omega
          nlinarith

/-- The number that π² / 6 is multiplied with. -/
theorem sum_le (n : ℕ) : (∑ i ∈ range (n + 1), n.choose i * (n + i).choose n * n.choose i : ℕ) * 320 ^ n ≤
    3549 ^ n := by
  have h : ∀ i ∈ range (n + 1), n.choose i * (n + i).choose n * n.choose i * 320 ^ n * 8 ^ n ≤
      (13 * 13 * 8) ^ n * (n.choose i * 13 ^ i * 8 ^ (n - i)) := by
    intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))
    have h1 := choose_mul_le i k 8 5
    have h2 := choose_mul_le (i + k) i 8 5
    have h3 := Nat.mul_le_mul h1 h2
    rw [Nat.add_sub_cancel_left]
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 1 by norm_num)
    have h4 := Nat.mul_le_mul_right ((i + k).choose i * 8 ^ k * 8 ^ (i + k)) h3
    calc _ = (i + k).choose i * (8 ^ i * 5 ^ k) * ((i + k + i).choose (i + k) * (8 ^ (i + k) * 5 ^ i)) *
          ((i + k).choose i * 8 ^ k * 8 ^ (i + k)) := by
          rw [show 320 = 8 * 8 * 5 by norm_num]; simp only [mul_pow, pow_add]; ring
      _ ≤ _ := h4
      _ = _ := by simp only [mul_pow, pow_add]; norm_num; ring
  have h2 := sum_le_sum h
  rw [← sum_mul, ← sum_mul, ← mul_sum] at h2
  have h3 : ∑ i ∈ range (n + 1), n.choose i * 13 ^ i * 8 ^ (n - i) = 21 ^ n := by
    rw [show (21 : ℕ) = 13 + 8 by norm_num, add_pow]
    exact sum_congr rfl fun i _ => by rw [Nat.cast_id]; ring
  rw [h3] at h2
  refine Nat.le_of_mul_le_mul_right (h2.trans_eq ?_) (show 0 < 8 ^ n by positivity)
  rw [← mul_pow, ← mul_pow]; norm_num

/-! ## Sums of 1 / ((t + i) (t + j)) -/

theorem hasSum_step (l : ℕ) :
    HasSum (fun s : ℕ => 1 / ((s : ℝ) + 1 + l) - 1 / ((s : ℝ) + 1 + (l + 1 : ℕ))) (1 / ((l : ℝ) + 1)) := by
  have hn : ∀ s : ℕ, 0 ≤ 1 / ((s : ℝ) + 1 + l) - 1 / ((s : ℝ) + 1 + (l + 1 : ℕ)) := by
    intro s
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast; linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  have h : ∀ k : ℕ, ∑ s ∈ range k, (1 / ((s : ℝ) + 1 + l) - 1 / ((s : ℝ) + 1 + (l + 1 : ℕ))) =
      1 / ((l : ℝ) + 1) - 1 / ((k : ℝ) + ((l : ℝ) + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  simp only [h]
  have := (tendsto_const_nhds (x := 1 / ((l : ℝ) + 1)) (f := Filter.atTop (α := ℕ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Filter.tendsto_atTop_add_const_right _ ((l : ℝ) + 1) tendsto_natCast_atTop_atTop))
  simpa using this

theorem dvd_lcm_of {n k : ℕ} (h0 : 0 < k) (h : k ≤ n) : ∃ z : ℤ, (lcmUpto n : ℝ) / k = z := by
  obtain ⟨c, hc⟩ : k ∣ lcmUpto n := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨h0, h⟩)
  refine ⟨c, ?_⟩
  have : (k : ℝ) ≠ 0 := by positivity
  rw [hc]; push_cast; field_simp

theorem pair_lt (n i j : ℕ) (hij : i < j) (hj : j ≤ n) : ∃ z : ℤ,
    HasSum (fun s : ℕ => 1 / (((s + 1 : ℕ) : ℝ) + i) * (1 / (((s + 1 : ℕ) : ℝ) + j)))
      (z / (lcmUpto n : ℝ) ^ 2) := by
  have hD : (lcmUpto n : ℝ) ≠ 0 := by exact_mod_cast lcmUpto_ne_zero n
  obtain ⟨u, hu⟩ := dvd_lcm_of (n := n) (k := j - i) (by omega) (by omega)
  have h1 : ∀ l ∈ Ico i j, ∃ z : ℤ, (lcmUpto n : ℝ) / (l + 1 : ℕ) = z := fun l hl =>
    dvd_lcm_of (by omega) (by have := mem_Ico.mp hl; omega)
  choose! w hw using h1
  refine ⟨u * ∑ l ∈ Ico i j, w l, ?_⟩
  have h2 := (hasSum_sum (s := Ico i j) fun l _ => hasSum_step l).mul_left (1 / ((j - i : ℕ) : ℝ))
  have hd : ((j - i : ℕ) : ℝ) = j - i := Nat.cast_sub hij.le
  have hd0 : (j : ℝ) - i ≠ 0 := by have : (i : ℝ) < j := by exact_mod_cast hij
                                   linarith
  convert h2 using 1
  · funext s
    have : ∑ l ∈ Ico i j, (1 / ((s : ℝ) + 1 + l) - 1 / ((s : ℝ) + 1 + (l + 1 : ℕ))) =
        1 / ((s : ℝ) + 1 + i) - 1 / ((s : ℝ) + 1 + j) := by
      have := sum_Ico_sub (fun l : ℕ => - (1 / ((s : ℝ) + 1 + l))) hij.le
      rw [show 1 / ((s : ℝ) + 1 + i) - 1 / ((s : ℝ) + 1 + j) =
        -(1 / ((s : ℝ) + 1 + j)) - -(1 / ((s : ℝ) + 1 + i)) by ring, ← this]
      exact sum_congr rfl fun l _ => by ring
    rw [this, hd]
    have p1 : (s : ℝ) + 1 + i ≠ 0 := by positivity
    have p2 : (s : ℝ) + 1 + j ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · push_cast
    rw [← hu, sum_congr rfl fun l hl => (hw l hl).symm]
    have : ∀ l ∈ Ico i j, (lcmUpto n : ℝ) / ((l + 1 : ℕ) : ℝ) = lcmUpto n * (1 / ((l : ℝ) + 1)) := by
      intro l _; push_cast; ring
    rw [sum_congr rfl this, ← mul_sum, hd]
    field_simp

theorem pair_eq (n i : ℕ) (hi : i ≤ n) : ∃ z : ℤ,
    HasSum (fun s : ℕ => 1 / (((s + 1 : ℕ) : ℝ) + i) * (1 / (((s + 1 : ℕ) : ℝ) + i)))
      (Real.pi ^ 2 / 6 + z / (lcmUpto n : ℝ) ^ 2) := by
  have hD : (lcmUpto n : ℝ) ≠ 0 := by exact_mod_cast lcmUpto_ne_zero n
  have h1 : ∀ l ∈ range i, ∃ z : ℤ, (lcmUpto n : ℝ) / (l + 1 : ℕ) = z := fun l hl =>
    dvd_lcm_of (by omega) (by have := mem_range.mp hl; omega)
  choose! w hw using h1
  refine ⟨-∑ l ∈ range i, w l ^ 2, ?_⟩
  have h2 := (hasSum_nat_add_iff' (i + 1)).mpr hasSum_zeta_two
  convert h2 using 1
  · funext s; push_cast; field_simp; ring
  · rw [sum_range_succ']
    push_cast
    rw [sum_congr rfl fun l hl => by rw [← hw l hl]]
    have : ∀ l ∈ range i, ((lcmUpto n : ℝ) / ((l + 1 : ℕ) : ℝ)) ^ 2 = lcmUpto n ^ 2 * (1 / ((l : ℝ) + 1) ^ 2) := by
      intro l _; push_cast; field_simp
    rw [sum_congr rfl this, ← mul_sum]
    field_simp
    simp
    ring

/-! ## The distance of π from decimal fractions -/

/-- The number that π² / 6 is multiplied with, up to its sign. -/
def big (n : ℕ) : ℕ := ∑ i ∈ range (n + 1), n.choose i * (n + i).choose n * n.choose i

theorem big_pos (n : ℕ) : 0 < big n := by
  refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos n)))
  simp

theorem form (n : ℕ) : ∃ (S : ℝ) (Y : ℤ), HasSum (fun s : ℕ => term n (s + 1)) S ∧
    (lcmUpto n : ℝ) ^ 2 * S = (-1) ^ n * ((lcmUpto n : ℝ) ^ 2 * big n) * (Real.pi ^ 2 / 6) + Y := by
  have hD : (lcmUpto n : ℝ) ≠ 0 := by exact_mod_cast lcmUpto_ne_zero n
  have h : ∀ i ∈ range (n + 1), ∀ j ∈ range (n + 1), ∃ z : ℤ,
      HasSum (fun s : ℕ => 1 / (((s + 1 : ℕ) : ℝ) + i) * (1 / (((s + 1 : ℕ) : ℝ) + j)))
        ((if i = j then Real.pi ^ 2 / 6 else 0) + z / (lcmUpto n : ℝ) ^ 2) := by
    intro i hi j hj
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨z, hz⟩ := pair_lt n i j h (by omega)
      exact ⟨z, by rw [ite_eq_right (by omega), zero_add]; exact hz⟩
    · subst h
      obtain ⟨z, hz⟩ := pair_eq n i (by omega)
      exact ⟨z, by rw [ite_eq_left rfl]; exact hz⟩
    · obtain ⟨z, hz⟩ := pair_lt n j i h (by omega)
      refine ⟨z, ?_⟩
      rw [ite_eq_right (by omega), zero_add]
      simpa only [mul_comm] using hz
  choose! z hz using h
  let a : ℕ → ℤ := fun i => (-1) ^ (n + i) * (n.choose i * (n + i).choose n : ℕ)
  let b : ℕ → ℤ := fun j => (-1) ^ j * (n.choose j : ℕ)
  refine ⟨∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (a i * b j : ℝ) *
    ((if i = j then Real.pi ^ 2 / 6 else 0) + z i j / (lcmUpto n : ℝ) ^ 2),
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i * b j * z i j, ?_, ?_⟩
  · have := hasSum_sum (s := range (n + 1)) fun i hi =>
      hasSum_sum (s := range (n + 1)) fun j hj => (hz i hi j hj).mul_left (a i * b j : ℝ)
    convert this using 1
    funext s
    rw [term, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [a, b]; push_cast; ring
  · simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mul_sum]
    congr 1
    · rw [big, Nat.cast_sum, mul_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left hi]
      have : (-1 : ℝ) ^ (n + i) * (-1) ^ i = (-1) ^ n := by
        rw [pow_add, mul_assoc, ← mul_pow]; norm_num
      simp only [a, b]; push_cast
      rw [← this]; ring
    · push_cast
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      field_simp

/-- The sum of the series is small. -/
theorem sum_small {n : ℕ} (hn : 220 ≤ n) {S : ℝ} (h : HasSum (fun s : ℕ => term n (s + 1)) S) :
    S ≤ 6 / 11 ^ n := by
  have h2 := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).mul_left (3 / (11 : ℝ) ^ n)
  refine (hasSum_le (fun s => ?_) h h2).trans ?_
  · rw [term_eq n (s + 1) (Nat.succ_pos s)]
    have h3 : (((s + 1 - 1).choose n : ℕ) : ℝ) * 11 ^ n ≤ 3 * ((s + 1 + n).choose n : ℕ) ^ 2 := by
      exact_mod_cast ratio n hn (s + 1) (Nat.succ_pos s)
    have hc : (0 : ℝ) < ((s + 1 + n).choose n : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hs : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    rw [show 3 / (11 : ℝ) ^ n * (1 / ((s + 1 : ℕ) : ℝ) ^ 2) = 3 / (11 ^ n * ((s + 1 : ℕ) : ℝ) ^ 2) by
      field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ((s + 1 : ℕ) : ℝ))]
  · have := Real.pi_lt_d2
    have := Real.pi_gt_three
    have h4 : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith
    calc _ ≤ 3 / (11 : ℝ) ^ n * 2 := by
          gcongr
          simpa using h4
      _ = _ := by ring

/-- The sum of the series is not too small. -/
theorem sum_large {n : ℕ} (hn : 0 < n) {S : ℝ} (h : HasSum (fun s : ℕ => term n (s + 1)) S) :
    64 ^ n / (729 ^ n * (16 * (n : ℝ) ^ 3)) ≤ S := by
  have hpos : ∀ s : ℕ, 0 ≤ term n (s + 1) := fun s => by
    rw [term_eq n (s + 1) (Nat.succ_pos s)]; positivity
  refine le_trans ?_ (le_hasSum h (2 * n - 1) fun s _ => hpos s)
  rw [show 2 * n - 1 + 1 = 2 * n by omega, term_eq n (2 * n) (by omega)]
  have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  have h2 : (2 * n - 1).choose n * (2 * n) = (2 * n).choose n * n := by
    have := Nat.choose_mul_succ_eq (2 * n - 1) n
    rwa [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - n = n by omega] at this
  have h3 : (2 * n + n).choose n * 4 ^ n ≤ 27 ^ n := by
    have := choose_mul_le n (2 * n) 1 2
    rw [one_pow, one_mul, pow_mul, show 1 + 2 = 3 from rfl, show n + 2 * n = 3 * n by ring, pow_mul] at this
    rwa [show 2 * n + n = 3 * n by ring]
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have hc : 0 < (2 * n + n).choose n := Nat.choose_pos (by omega)
  have key : 64 ^ n * ((2 * n) ^ 2 * (2 * n + n).choose n ^ 2) ≤
      (2 * n - 1).choose n * (729 ^ n * (16 * n ^ 3)) := by
    have h4 := Nat.pow_le_pow_left h3 2
    have h5 := Nat.mul_le_mul h4 h1
    have e1 : (27 : ℕ) ^ n * 27 ^ n = 729 ^ n := by rw [← mul_pow]; norm_num
    have e2 : (4 : ℕ) ^ n * 4 ^ n * 4 ^ n = 64 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
    rw [← e1, ← e2]
    calc _ = ((2 * n + n).choose n * 4 ^ n) ^ 2 * 4 ^ n * (4 * n ^ 2) := by ring
      _ ≤ (27 ^ n) ^ 2 * (2 * n * (2 * n).choose n) * (4 * n ^ 2) := Nat.mul_le_mul_right _ h5
      _ = (27 ^ n) ^ 2 * ((2 * n).choose n * n) * (8 * n ^ 2) := by ring
      _ = _ := by rw [← h2]; ring
  have hc' : (0 : ℝ) < ((2 * n + n).choose n : ℕ) := by exact_mod_cast hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast key

/-! Comparisons of numbers with many digits, as comparisons of logarithms. -/

/-- Logarithms of a comparison between products of powers, which the kernel checks. -/
theorem log_pows {a b c i j k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a ^ i ≤ b ^ j * c ^ k) :
    (i : ℝ) * Real.log a ≤ j * Real.log b + k * Real.log c := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h1 : (a : ℝ) ^ i ≤ b ^ j * c ^ k := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h1
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at this

theorem log_2154 : 3 * Real.log 2154 ≤ 10 * Real.log 10 := by
  simpa using log_pows (a := 2154) (b := 10) (c := 1) (i := 3) (j := 10) (k := 1)
    (by decide) (by decide) (by decide) (by decide +kernel)
theorem log_3549 : 200 * Real.log 3549 ≤ 209 * Real.log 10 + 200 * Real.log 320 := by
  exact_mod_cast log_pows (a := 3549) (b := 10) (c := 320) (i := 200) (j := 209) (k := 200)
    (by decide) (by decide) (by decide) (by decide +kernel)
theorem log_11 : 76 * Real.log 10 ≤ 73 * Real.log 11 := by
  simpa using log_pows (a := 10) (b := 11) (c := 1) (i := 76) (j := 73) (k := 1)
    (by decide) (by decide) (by decide) (by decide +kernel)
theorem log_729 : 1000 * Real.log 729 ≤ 1057 * Real.log 10 + 1000 * Real.log 64 := by
  exact_mod_cast log_pows (a := 729) (b := 10) (c := 64) (i := 1000) (j := 1057) (k := 1000)
    (by decide) (by decide) (by decide) (by decide +kernel)

/-- A fraction with n places after the point is never closer to π than this. So 45 n + 720 digits
of π always tell on which side of such a fraction it lies, however many of them are 0 or 9. -/
theorem pi_far {n e : ℕ} (he : e = 45 * n + 720) (m : ℕ) :
    1 / (10 : ℝ) ^ e < |Real.pi - m / 10 ^ n| := by
  by_contra hcon
  push Not at hcon
  have her : (e : ℝ) = 45 * n + 720 := by rw [he]; push_cast; ring
  obtain ⟨N, hN⟩ : ∃ N, N = 21 * n + 330 := ⟨_, rfl⟩
  obtain ⟨S, Y, hS, hY⟩ := form N
  have hS1 := sum_small (by omega) hS
  have hS2 := sum_large (by omega) hS
  have hD : (0 : ℝ) < lcmUpto N := by exact_mod_cast lcmUpto_pos N
  have hA : (0 : ℝ) < big N := by exact_mod_cast big_pos N
  have hNr : (N : ℝ) = 21 * n + 330 := by rw [hN]; push_cast; ring
  have hN0 : (0 : ℝ) < N := by rw [hNr]; positivity
  -- logarithms of everything
  have L1 := log_ten_gt
  have L2 := log_ten_lt
  have lD := log_lcm_le N (by omega)
  have lN : Real.log N ≤ Real.log 10 * (0.000202 * N + 2.9) := by
    have h1 : Real.log N = Real.log (N / 2154) + Real.log 2154 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; field_simp
    have h2 := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) / 2154 by positivity)
    have h3 := log_2154
    nlinarith
  have lA : Real.log (big N) ≤ Real.log 10 * (1.045 * N) := by
    have h1 : (big N : ℝ) * 320 ^ N ≤ 3549 ^ N := by exact_mod_cast sum_le N
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
    have h3 := log_3549
    nlinarith
  have l11 := log_11
  have l729 := log_729
  have l100 (x : ℝ) (h0 : 0 < x) (h : x ≤ 100) : Real.log x ≤ 2 * Real.log 10 := by
    have := Real.log_le_log h0 (show x ≤ 10 ^ 2 by linarith)
    rw [Real.log_pow] at this; exact_mod_cast this
  have hnL : 0 ≤ Real.log 10 * n := by positivity
  have heL : (e : ℝ) * Real.log 10 = 45 * (Real.log 10 * n) + 720 * Real.log 10 := by rw [her]; ring
  have hNn : (N : ℝ) * Real.log 10 = 21 * (Real.log 10 * n) + 330 * Real.log 10 := by rw [hNr]; ring
  have h11 := mul_le_mul_of_nonneg_left l11 hN0.le
  have h729 := mul_le_mul_of_nonneg_left l729 hN0.le
  -- the three comparisons
  have U : 72 * (lcmUpto N : ℝ) ^ 2 * 10 ^ (2 * n) ≤ 11 ^ N := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have := l100 72 (by norm_num) (by norm_num)
    push_cast
    nlinarith
  have V1 : 14 * (lcmUpto N : ℝ) ^ 2 * big N * 10 ^ (2 * n) < 10 ^ e := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    have := l100 14 (by norm_num) (by norm_num)
    push_cast
    nlinarith
  have V2 : 7 * big N * (729 ^ N * (16 * (N : ℝ) ^ 3)) < 6 * 64 ^ N * 10 ^ e := by
    have h : 19 * big N * (729 ^ N * (N : ℝ) ^ 3) < 64 ^ N * 10 ^ e := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      have := l100 19 (by norm_num) (by norm_num)
      push_cast
      nlinarith
    have : 0 < big N * (729 ^ N * (N : ℝ) ^ 3) := by positivity
    nlinarith
  -- what the fraction gives in place of π
  set E : ℝ := 10 ^ e with hE
  have hE0 : 0 < E := by positivity
  set r : ℝ := m / 10 ^ n with hr
  have hr0 : 0 ≤ r := by positivity
  have hEl : 1 / E ≤ 1 / 10 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (10 : ℝ) = 10 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpi := Real.pi_lt_d2
  have hpi3 := Real.pi_gt_three
  have hr1 : r ≤ 3.25 := by have := (abs_le.mp (hcon.trans hEl)).1; linarith
  have hdist : |Real.pi ^ 2 / 6 - r ^ 2 / 6| ≤ 7 / 6 / E := by
    rw [show Real.pi ^ 2 / 6 - r ^ 2 / 6 = (Real.pi - r) * ((Real.pi + r) / 6) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ (Real.pi + r) / 6 by positivity)]
    calc _ ≤ 1 / E * (7 / 6) := by gcongr; linarith
      _ = _ := by ring
  set D : ℝ := ((lcmUpto N : ℕ) : ℝ) with hDdef
  set A : ℝ := ((big N : ℕ) : ℝ) with hAdef
  set V : ℝ := (-1) ^ N * (D ^ 2 * A) * (r ^ 2 / 6) + Y with hV
  have hdiff : |D ^ 2 * S - V| ≤ D ^ 2 * A * (7 / 6 / E) := by
    rw [hY, hV, show (-1) ^ N * (D ^ 2 * A) * (Real.pi ^ 2 / 6) + Y - ((-1) ^ N * (D ^ 2 * A) * (r ^ 2 / 6) + Y)
      = (-1) ^ N * ((D ^ 2 * A) * (Real.pi ^ 2 / 6 - r ^ 2 / 6)) by ring, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_mul, abs_of_pos (show 0 < D ^ 2 * A by positivity)]
    gcongr
  by_cases hV0 : V = 0
  · rw [hV0, sub_zero] at hdiff
    have h1 := (le_abs_self _).trans hdiff
    have h2 : S ≤ A * (7 / 6 / E) := by
      refine le_of_mul_le_mul_left ?_ (show 0 < D ^ 2 by positivity)
      linarith
    have h3 := hS2.trans h2
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : A * (7 / 6 / E) * (729 ^ N * (16 * (N : ℝ) ^ 3)) * (6 * E) =
        7 * A * (729 ^ N * (16 * (N : ℝ) ^ 3)) := by field_simp
    have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 6 * E by positivity)
    rw [h4] at h5
    linarith
  · have hq : (0 : ℝ) < 10 ^ (2 * n) := by positivity
    have hint : ∃ k : ℤ, V * (6 * 10 ^ (2 * n)) = k := by
      refine ⟨(-1) ^ N * ((lcmUpto N : ℤ) ^ 2 * (big N : ℤ)) * (m : ℤ) ^ 2 + Y * (6 * 10 ^ (2 * n)), ?_⟩
      rw [hV, hr]; push_cast
      rw [show (10 : ℝ) ^ (2 * n) = (10 ^ n) ^ 2 by rw [← pow_mul, mul_comm]]
      field_simp
      rw [hDdef, hAdef]; ring
    obtain ⟨k, hk⟩ := hint
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, _root_.mul_eq_zero] at hk
      rcases hk with h | h
      · exact hV0 h
      · linarith
    have h1 : 1 ≤ |V| * (6 * 10 ^ (2 * n)) := by
      rw [← abs_of_pos (show (0 : ℝ) < 6 * 10 ^ (2 * n) by positivity), ← abs_mul, hk]
      exact_mod_cast Int.one_le_abs hk0
    have hS0 : 0 ≤ S := le_trans (by positivity) hS2
    have h2 : D ^ 2 * S * (12 * 10 ^ (2 * n)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hS1 (show 0 ≤ D ^ 2 * (12 * 10 ^ (2 * n)) by positivity)
      have e : D ^ 2 * (12 * 10 ^ (2 * n)) * (6 / 11 ^ N) = 72 * D ^ 2 * 10 ^ (2 * n) / 11 ^ N := by ring
      have h3 : 72 * D ^ 2 * 10 ^ (2 * n) / 11 ^ N ≤ 1 := (div_le_one (by positivity)).mpr U
      linarith
    have h3 : |V| ≤ D ^ 2 * S + D ^ 2 * A * (7 / 6 / E) := by
      have := abs_sub_abs_le_abs_sub V (D ^ 2 * S)
      rw [abs_sub_comm, abs_of_nonneg (show 0 ≤ D ^ 2 * S by positivity)] at this
      linarith
    have h4 : D ^ 2 * A * (7 / 6 / E) * (12 * 10 ^ (2 * n)) = 14 * D ^ 2 * A * 10 ^ (2 * n) / E := by
      field_simp; ring
    have h5 : 14 * D ^ 2 * A * 10 ^ (2 * n) / E < 1 := (div_lt_one hE0).mpr V1
    have h6 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 12 * 10 ^ (2 * n) by positivity)
    linarith

end BetterBound.PiDigits
