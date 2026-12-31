import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace BetterBound.PiDigits
open Nat Finset

/-- One term of the binomial theorem. -/
theorem choose_mul_le (a b x y : ℕ) : (a + b).choose a * (x ^ a * y ^ b) ≤ (x + y) ^ (a + b) := by
  rw [add_pow]
  have := single_le_sum (f := fun m => x ^ m * y ^ (a + b - m) * (a + b).choose m)
    (fun i _ => Nat.zero_le _) (mem_range.mpr (show a < a + b + 1 by omega))
  rw [mul_comm]
  simpa using this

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

end BetterBound.PiDigits
