import BetterBound.Expectations
import BetterBound.Problems.GreatestCommonDivisor.Reference

/-!
# What Euclid's method costs on average

Every round leaves a smaller pair (x, y). The pairs (a, b) that lead to it after some rounds are
(p x + q y, r x + s y), one for each four numbers p, q, r, s of a certain kind, and r and s are
enough to tell them apart. So the rounds on all pairs can be counted by the numbers r, s, x, y
with r x + s y ≤ n. For each r and s these are the points of a triangle of area n² / (2 r s).
The sum of 1/(r s) is the square of a sum of 1/r, about (log n)². Since r and s are never both
even, a part of it can be left out.
-/

namespace BetterBound.Problems.GreatestCommonDivisor

open Finset

/-- What a round on `x` and `y` costs. -/
def round (x y : ℕ) : ℕ := 18 + x.log2 + y.log2

/-- What all rounds on `x` and `y` cost. -/
def rounds (x y : ℕ) : ℕ := cost x y - 5

theorem rounds_eq {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) : rounds x y =
    round x y + ((if x < y then rounds x (y - x) else 0) + if y < x then rounds (x - y) y else 0) := by
  have h5 : ∀ a b, 5 ≤ cost a b := fun a b => by rw [cost]; split_ifs <;> omega
  have h1 := h5 x (y - x)
  have h2 := h5 (x - y) y
  unfold rounds round
  rw [cost]
  rcases lt_trichotomy x y with h | rfl | h
  · simp only [h, not_lt_of_gt h, if_true, if_false]; split_ifs <;> omega
  · have : cost (x - x) x = 5 := by rw [cost]; simp
    simp only [lt_irrefl, if_false, this]; split_ifs <;> omega
  · simp only [h, not_lt_of_gt h, if_true, if_false]; split_ifs <;> omega

/-- The first round on every pair of `A`, and the rounds on what it leaves. -/
theorem sum_rounds (A : Finset (ℕ × ℕ)) (hA : ∀ p ∈ A, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    ∑ p ∈ A, rounds p.1 p.2 = ∑ p ∈ A, round p.1 p.2 +
      (∑ p ∈ A with p.1 < p.2, rounds p.1 (p.2 - p.1) +
        ∑ p ∈ A with p.2 < p.1, rounds (p.1 - p.2) p.2) := by
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p hp => rounds_eq (hA p hp).1 (hA p hp).2

/-- The pairs of numbers from 1 to `n`. -/
def square (n : ℕ) : Finset (ℕ × ℕ) := Icc 1 n ×ˢ Icc 1 n

/-- The pairs (x, y) with r x + s y ≤ n. -/
def triangle (n r s : ℕ) : Finset (ℕ × ℕ) := {p ∈ square n | r * p.1 + s * p.2 ≤ n}

theorem mem_triangle {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {p : ℕ × ℕ} :
    p ∈ triangle n r s ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ r * p.1 + s * p.2 ≤ n := by
  have h1 := Nat.le_mul_of_pos_left p.1 hr
  have h2 := Nat.le_mul_of_pos_left p.2 hs
  simp only [triangle, square, mem_filter, mem_product, mem_Icc]
  omega

/-- What the rounds on all pairs of a triangle cost. -/
def all (n r s : ℕ) : ℕ := ∑ p ∈ triangle n r s, rounds p.1 p.2

/-- What the first round on all of them costs. -/
def first (n r s : ℕ) : ℕ := ∑ p ∈ triangle n r s, round p.1 p.2

/-- The pairs with x < y and their differences. -/
theorem sum_left (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∑ p ∈ triangle n r s with p.1 < p.2, rounds p.1 (p.2 - p.1) = all n (r + s) s := by
  refine sum_nbij' (fun p => (p.1, p.2 - p.1)) (fun p => (p.1, p.2 + p.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_triangle hr hs, mem_triangle (Nat.le_add_right_of_le hr) hs] at h ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h.2
    refine ⟨h.1.1, by omega, ?_⟩
    rw [show x + d + 1 - x = d + 1 by omega]; linarith [h.1.2.2]
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_triangle hr hs, mem_triangle (Nat.le_add_right_of_le hr) hs] at h ⊢
    exact ⟨⟨h.1, by omega, by linarith [h.2.2]⟩, by omega⟩
  · rintro ⟨x, y⟩ h; simp only [mem_filter] at h; simp only [Prod.mk.injEq, true_and]; omega
  · rintro ⟨x, y⟩ _; simp
  · rintro ⟨x, y⟩ _; rfl

/-- The pairs with y < x and their differences. -/
theorem sum_right (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∑ p ∈ triangle n r s with p.2 < p.1, rounds (p.1 - p.2) p.2 = all n r (r + s) := by
  refine sum_nbij' (fun p => (p.1 - p.2, p.2)) (fun p => (p.1 + p.2, p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_triangle hr hs, mem_triangle hr (Nat.le_add_right_of_le hr)] at h ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h.2
    refine ⟨by omega, h.1.2.1, ?_⟩
    rw [show y + d + 1 - y = d + 1 by omega]; linarith [h.1.2.2]
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_triangle hr hs, mem_triangle hr (Nat.le_add_right_of_le hr)] at h ⊢
    exact ⟨⟨by omega, h.2.1, by linarith [h.2.2]⟩, by omega⟩
  · rintro ⟨x, y⟩ h; simp only [mem_filter] at h; simp only [Prod.mk.injEq, and_true]; omega
  · rintro ⟨x, y⟩ _; simp
  · rintro ⟨x, y⟩ _; rfl

theorem all_eq (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    all n r s = first n r s + (all n (r + s) s + all n r (r + s)) := by
  rw [← sum_left n r s hr hs, ← sum_right n r s hr hs]
  exact sum_rounds _ fun p hp => ⟨((mem_triangle hr hs).mp hp).1, ((mem_triangle hr hs).mp hp).2.1⟩

theorem all_eq_zero {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (h : n < r + s) : all n r s = 0 := by
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := (mem_triangle hr hs).mp hp
  have := Nat.le_mul_of_pos_right r h1
  have := Nat.le_mul_of_pos_right s h2
  omega

/-- The pairs from 1 to `n` that are not both even. -/
def mixed (n : ℕ) : Finset (ℕ × ℕ) := {p ∈ square n | ¬ (p.1 % 2 = 0 ∧ p.2 % 2 = 0)}

theorem mem_mixed {n : ℕ} {p : ℕ × ℕ} : p ∈ mixed n ↔
    ((1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n) ∧ ¬ (p.1 % 2 = 0 ∧ p.2 % 2 = 0) := by
  simp only [mixed, square, mem_filter, mem_product, mem_Icc]

/-- Added up over all r and s, what the later rounds cost cancels out. -/
theorem all_le (n : ℕ) : all n 1 1 ≤ ∑ p ∈ mixed n, first n p.1 p.2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [all_eq_zero le_rfl le_rfl (by omega)]; exact Nat.zero_le _
  have h1 : ∑ p ∈ mixed n, all n (p.1 + p.2) p.2 ≤ ∑ p ∈ mixed n with p.2 < p.1, all n p.1 p.2 := by
    rw [← sum_filter_add_sum_filter_not (mixed n) (fun p => p.1 + p.2 ≤ n),
      sum_eq_zero (s := filter (fun p => ¬ p.1 + p.2 ≤ n) _), add_zero]
    · refine sum_le_sum_of_injOn (fun p => (p.1 + p.2, p.2)) ?_ ?_ ?_ <;> sorry
    · intro p hp
      simp only [mem_filter, mem_mixed] at hp
      exact all_eq_zero (by omega) (by omega) (by omega)
  have h2 : ∑ p ∈ mixed n, all n p.1 (p.1 + p.2) ≤ ∑ p ∈ mixed n with p.1 < p.2, all n p.1 p.2 := by
    sorry
  have h3 : ∑ p ∈ mixed n, all n p.1 p.2 = ∑ p ∈ mixed n, first n p.1 p.2 +
      (∑ p ∈ mixed n, all n (p.1 + p.2) p.2 + ∑ p ∈ mixed n, all n p.1 (p.1 + p.2)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have := mem_mixed.mp hp
    exact all_eq n p.1 p.2 (by omega) (by omega)
  have h4 : all n 1 1 + (∑ p ∈ mixed n with p.2 < p.1, all n p.1 p.2 +
      ∑ p ∈ mixed n with p.1 < p.2, all n p.1 p.2) ≤ ∑ p ∈ mixed n, all n p.1 p.2 := by
    rw [sum_filter, sum_filter, ← sum_add_distrib,
      ← add_sum_erase _ (fun p => all n p.1 p.2) (mem_mixed.mpr (by simp; omega) : (1, 1) ∈ mixed n),
      ← add_sum_erase _ (fun p => _ + _) (mem_mixed.mpr (by simp; omega) : (1, 1) ∈ mixed n)]
    simp only [lt_irrefl, if_false, zero_add]
    gcongr with p hp
    split_ifs <;> omega
  omega

end BetterBound.Problems.GreatestCommonDivisor
