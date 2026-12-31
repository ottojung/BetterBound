import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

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

end BetterBound.PiDigits
