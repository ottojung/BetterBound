import BetterBound.Library.PiABC

namespace BetterBound.PiDigits
open Nat Finset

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
