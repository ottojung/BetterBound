import BetterBound.Problems.GreatestCommonDivisor
import BetterBound.Certify
import BetterBound.Expectations

/-! # The starting program for `greatest-common-divisor`

Euclid's method from about 300 BC, in its first form: take the smaller number away from the
larger one, again and again, until one of them is 0. The other one is the answer.
-/

open scoped ENNReal
open BetterBound BetterBound.Problems BetterBound.Problems.GreatestCommonDivisor

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- How many steps the program takes. -/
def cost (a b : Nat) : Nat :=
  if a = 0 then 5 else if b = 0 then 9 else
    18 + a.log2 + b.log2 + if a < b then cost a (b - a) else cost (a - b) b
termination_by a + b

/-- Taking `b` away from `a` changes nothing about which numbers divide both. -/
theorem dvd_sub_iff {a b : Nat} (h : b ≤ a) (d : Nat) : d ∣ a - b ∧ d ∣ b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun ⟨h1, h2⟩ => ⟨by have := Nat.dvd_add h1 h2; rwa [Nat.sub_add_cancel h] at this, h2⟩,
    fun ⟨h1, h2⟩ => ⟨Nat.dvd_sub h1 h2, h2⟩⟩

theorem run (m : Nat) : ∀ a b t, a + b ≤ m →
    Calls program 0 [.int a, .int b] ⟨[], t⟩ fun v s =>
      (∃ g : Nat, v = .int g ∧ ∀ d, d ∣ g ↔ d ∣ a ∧ d ∣ b) ∧ s.steps = t + cost a b := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a b t hm
    rw [cost]
    enter
    split
    · next h => subst h; exact ⟨⟨b, rfl, by simp⟩, rfl⟩
    · next h =>
      split
      · next h' => subst h'; exact ⟨⟨a, rfl, by simp⟩, rfl⟩
      · next h' =>
        split
        · next hlt =>
          have h1 : shorter a b = a.log2 := by simp [shorter, Nat.min_eq_left (Nat.le_of_lt hlt)]
          have h2 : longest b a (b - a) = b.log2 := by
            unfold longest; congr 1; omega
          rw [show (b : Int) - a = (b - a : Nat) by omega] at h2 ⊢
          refine (ih (m - a) (by omega) a (b - a) _ (by omega)).mono
            fun v s ⟨⟨g, h3, h4⟩, h5⟩ => ⟨⟨g, h3, fun d => ?_⟩, by omega⟩
          rw [h4, and_comm, dvd_sub_iff (by omega), and_comm]
        · next hlt =>
          have h1 : shorter a b = b.log2 := by simp [shorter, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
          have h2 : longest a b (a - b) = a.log2 := by
            unfold longest; congr 1; omega
          rw [show (a : Int) - b = (a - b : Nat) by omega] at h2 ⊢
          refine (ih (m - b) (by omega) (a - b) b _ (by omega)).mono
            fun v s ⟨⟨g, h3, h4⟩, h5⟩ => ⟨⟨g, h3, fun d => ?_⟩, by omega⟩
          rw [h4, dvd_sub_iff (by omega)]

/-- The program is right, and this is how many steps it takes. -/
theorem spec (a b : Nat) : program.Answers (args a b) fun d n =>
    Correct a b d ∧ n = cost a b := by
  simp only [Program.Answers, args, putAll, Data.put]
  refine (run (a + b) a b 0 (Nat.le_refl _)).mono ?_
  rintro _ s ⟨⟨g, rfl, h1⟩, h2⟩
  have h3 := (h1 g).mp (Nat.dvd_refl g)
  exact ⟨.int g, rfl, ⟨g, rfl, h3.1, h3.2, fun d h4 h5 => (h1 d).mpr ⟨h4, h5⟩⟩, by omega⟩

/-!
# What Euclid's method costs on average

Every round leaves a smaller pair (x, y). The pairs (a, b) that lead to it after some rounds are
(p x + q y, r x + s y), one for each four numbers p, q, r, s of a certain kind, and r and s are
enough to tell them apart. So the rounds on all pairs can be counted by the numbers r, s, x, y
with r x + s y ≤ n. For each r and s these are the points of a triangle of area n² / (2 r s).
The sum of 1/(r s) is the square of a sum of 1/r, about (log n)². Since r and s are never both
even, a part of it can be left out.
-/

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
  · simp only [h, not_lt_of_gt h, ite_true, ite_false]; split_ifs <;> omega
  · have : cost (x - x) x = 5 := by rw [cost]; simp
    simp only [lt_irrefl, ite_false, this]; split_ifs <;> omega
  · simp only [h, not_lt_of_gt h, ite_true, ite_false]; split_ifs <;> omega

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
theorem sum_left (n r s : ℕ) (hs : 1 ≤ s) :
    ∑ p ∈ triangle n r s with p.1 < p.2, rounds p.1 (p.2 - p.1) = all n (r + s) s := by
  refine sum_nbij' (fun p => (p.1, p.2 - p.1)) (fun p => (p.1, p.2 + p.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [triangle, square, mem_filter, mem_product, mem_Icc] at h ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h.2
    refine ⟨by omega, ?_⟩
    rw [show x + d + 1 - x = d + 1 by omega]; linarith [h.1.2]
  · rintro ⟨x, y⟩ h
    simp only [triangle, square, mem_filter, mem_product, mem_Icc] at h ⊢
    have h1 : r * x + s * (y + x) ≤ n := by linarith [h.2]
    have h2 := Nat.le_mul_of_pos_left (y + x) hs
    omega
  · rintro ⟨x, y⟩ h; simp only [mem_filter] at h; simp only [Prod.mk.injEq, true_and]; omega
  · rintro ⟨x, y⟩ _; simp
  · rintro ⟨x, y⟩ _; rfl

/-- The pairs with y < x and their differences. -/
theorem sum_right (n r s : ℕ) (hr : 1 ≤ r) :
    ∑ p ∈ triangle n r s with p.2 < p.1, rounds (p.1 - p.2) p.2 = all n r (r + s) := by
  refine sum_nbij' (fun p => (p.1 - p.2, p.2)) (fun p => (p.1 + p.2, p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [triangle, square, mem_filter, mem_product, mem_Icc] at h ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h.2
    refine ⟨by omega, ?_⟩
    rw [show y + d + 1 - y = d + 1 by omega]; linarith [h.1.2]
  · rintro ⟨x, y⟩ h
    simp only [triangle, square, mem_filter, mem_product, mem_Icc] at h ⊢
    have h1 : r * (x + y) + s * y ≤ n := by linarith [h.2]
    have h2 := Nat.le_mul_of_pos_left (x + y) hr
    omega
  · rintro ⟨x, y⟩ h; simp only [mem_filter] at h; simp only [Prod.mk.injEq, and_true]; omega
  · rintro ⟨x, y⟩ _; simp
  · rintro ⟨x, y⟩ _; rfl

theorem all_eq (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    all n r s = first n r s + (all n (r + s) s + all n r (r + s)) := by
  rw [← sum_left n r s hs, ← sum_right n r s hr]
  exact sum_rounds _ fun p hp => ⟨((mem_triangle hr hs).mp hp).1, ((mem_triangle hr hs).mp hp).2.1⟩

theorem all_eq_zero {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (h : n < r + s) : all n r s = 0 := by
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := (mem_triangle hr hs).mp hp
  have := Nat.le_mul_of_pos_right r h1
  have := Nat.le_mul_of_pos_right s h2
  omega

/-- The same for all pairs of numbers up to `n`. -/
theorem sum_square (n : ℕ) :
    ∑ p ∈ square n, rounds p.1 p.2 = ∑ p ∈ square n, round p.1 p.2 + 2 * all n 1 1 := by
  have h1 : triangle n 0 1 = square n := filter_true_of_mem fun p hp => by
    simp only [square, mem_product, mem_Icc] at hp; omega
  have h2 : triangle n 1 0 = square n := filter_true_of_mem fun p hp => by
    simp only [square, mem_product, mem_Icc] at hp; omega
  have h3 := sum_left n 0 1 le_rfl
  have h4 := sum_right n 1 0 le_rfl
  rw [h1] at h3
  rw [h2] at h4
  rw [sum_rounds _ fun p hp => by simp only [square, mem_product, mem_Icc] at hp; omega, h3, h4,
    two_mul]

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
      sum_eq_zero (s := (mixed n).filter fun p => ¬ p.1 + p.2 ≤ n), add_zero]
    · rw [← sum_image (s := (mixed n).filter fun p => p.1 + p.2 ≤ n) (f := fun p => all n p.1 p.2)
        (g := fun p => (p.1 + p.2, p.2))]
      · refine sum_le_sum_of_subset fun q hq => ?_
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        simp only [mem_filter, mem_mixed] at hp ⊢
        omega
      · rintro ⟨r, s⟩ _ ⟨r', s'⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        omega
    · intro p hp
      simp only [mem_filter, mem_mixed] at hp
      exact all_eq_zero (by omega) (by omega) (by omega)
  have h2 : ∑ p ∈ mixed n, all n p.1 (p.1 + p.2) ≤ ∑ p ∈ mixed n with p.1 < p.2, all n p.1 p.2 := by
    rw [← sum_filter_add_sum_filter_not (mixed n) (fun p => p.1 + p.2 ≤ n),
      sum_eq_zero (s := (mixed n).filter fun p => ¬ p.1 + p.2 ≤ n), add_zero]
    · rw [← sum_image (s := (mixed n).filter fun p => p.1 + p.2 ≤ n) (f := fun p => all n p.1 p.2)
        (g := fun p => (p.1, p.1 + p.2))]
      · refine sum_le_sum_of_subset fun q hq => ?_
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        simp only [mem_filter, mem_mixed] at hp ⊢
        omega
      · rintro ⟨r, s⟩ _ ⟨r', s'⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        omega
    · intro p hp
      simp only [mem_filter, mem_mixed] at hp
      exact all_eq_zero (by omega) (by omega) (by omega)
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
    simp only [lt_irrefl, ite_false, zero_add]
    gcongr with p hp
    split_ifs <;> omega
  omega

/-! ## The triangles -/

theorem sum_column (n s k : ℕ) : 2 * s * ∑ y ∈ Icc 1 k, (n - s * y) + (n - s * k) ^ 2 ≤ n ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega)]
    refine le_trans ?_ ih
    rcases Nat.le_total (s * (k + 1)) n with h | h
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left, show s * (k + 1) + u - s * k = u + s by rw [mul_add]; omega]
      nlinarith
    · rw [Nat.sub_eq_zero_of_le h]; nlinarith [Nat.zero_le ((n - s * k) ^ 2)]

/-- A triangle has at most as many points as its area. -/
theorem card_triangle (n r s : ℕ) (hr : 1 ≤ r) : 2 * (r * s) * #(triangle n r s) ≤ n ^ 2 := by
  have h1 : r * #(triangle n r s) ≤ ∑ y ∈ Icc 1 n, (n - s * y) := by
    rw [triangle, square, card_filter, sum_product_right, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← card_filter]
    have h2 : filter (fun x => r * x + s * y ≤ n) (Icc 1 n) ⊆ Icc 1 ((n - s * y) / r) := by
      intro x hx
      simp only [mem_filter, mem_Icc] at hx ⊢
      exact ⟨hx.1.1, (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; omega)⟩
    calc _ ≤ r * ((n - s * y) / r) := by
          gcongr; exact (card_le_card h2).trans (by simp)
      _ ≤ _ := Nat.mul_div_le _ _
  have h2 := sum_column n s n
  calc 2 * (r * s) * #(triangle n r s) = 2 * s * (r * #(triangle n r s)) := by ring
    _ ≤ 2 * s * ∑ y ∈ Icc 1 n, (n - s * y) := by gcongr
    _ ≤ n ^ 2 := by omega

/-- 1 / r, a billion times larger and rounded up. -/
def weight (r : ℕ) : ℕ := 10 ^ 9 / r + 1

/-- The same times the binary digits of the largest x in a triangle. -/
def weightLog (n r : ℕ) : ℕ := weight r * (n / r).log2

theorem le_weight {r : ℕ} (hr : 1 ≤ r) : 10 ^ 9 ≤ r * weight r := by
  have := Nat.lt_mul_div_succ (10 ^ 9) hr
  unfold weight; omega

theorem first_le {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) : 2 * 10 ^ 18 * first n r s ≤
    n ^ 2 * (18 * (weight r * weight s) + (weightLog n r * weight s + weight r * weightLog n s)) := by
  have h1 : first n r s ≤ #(triangle n r s) * (18 + (n / r).log2 + (n / s).log2) := by
    rw [first, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨-, -, h⟩ := (mem_triangle hr hs).mp hp
    have h2 : p.1.log2 ≤ (n / r).log2 :=
      log2_mono ((Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; omega))
    have h3 : p.2.log2 ≤ (n / s).log2 :=
      log2_mono ((Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; omega))
    unfold round; omega
  have h2 := card_triangle n r s hr
  calc _ ≤ 2 * (10 ^ 9 * 10 ^ 9) * (#(triangle n r s) * (18 + (n / r).log2 + (n / s).log2)) := by
        gcongr; norm_num
    _ ≤ 2 * ((r * weight r) * (s * weight s)) *
        (#(triangle n r s) * (18 + (n / r).log2 + (n / s).log2)) := by
      gcongr <;> exact le_weight (by assumption)
    _ = 2 * (r * s) * #(triangle n r s) *
        (weight r * weight s * (18 + (n / r).log2 + (n / s).log2)) := by ring
    _ ≤ n ^ 2 * (weight r * weight s * (18 + (n / r).log2 + (n / s).log2)) := by gcongr
    _ = _ := by unfold weightLog; ring

/-! ## The sums, worked out for numbers from 0 to 65,535 -/

/-- `f a + f (a + 1) + ...`, a sum of 2^k numbers, added up by halves. -/
def total (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | k + 1, a => total f k a + total f k (a + 2 ^ k)

theorem total_eq (f : ℕ → ℕ) (k : ℕ) : ∀ a, total f k a = ∑ i ∈ range (2 ^ k), f (a + i) := by
  induction k with
  | zero => intro a; simp [total]
  | succ k ih =>
    intro a
    rw [total, ih, ih, pow_succ, mul_two, sum_range_add]
    simp only [add_assoc]

/-- The sum over the numbers from 1 to 65,535 is at most what `total` gives. -/
theorem sum_le_total (f : ℕ → ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∑ r ∈ Icc 1 65535 with p r, f r ≤ total (fun r => if p r then f r else 0) 16 0 := by
  rw [total_eq, sum_filter]
  simp only [zero_add]
  exact sum_le_sum_of_subset fun r hr => by simp only [mem_Icc, mem_range] at hr ⊢; omega

theorem odd_weight : ∑ r ∈ Icc 1 65535 with r % 2 = 1, weight r ≤ 6180375321 :=
  (sum_le_total _ _).trans (by decide +kernel)
theorem even_weight : ∑ r ∈ Icc 1 65535 with ¬ r % 2 = 1, weight r ≤ 5487220653 :=
  (sum_le_total _ _).trans (by decide +kernel)
theorem odd_log : ∑ r ∈ Icc 1 65535 with r % 2 = 1, weightLog 65535 r ≤ 51141539824 :=
  (sum_le_total _ _).trans (by decide +kernel)
theorem even_log : ∑ r ∈ Icc 1 65535 with ¬ r % 2 = 1, weightLog 65535 r ≤ 40167132057 :=
  (sum_le_total _ _).trans (by decide +kernel)
theorem sum_log : ∑ x ∈ Icc 1 65535, x.log2 ≤ 917506 := by
  simpa using (sum_le_total Nat.log2 (fun _ => True)).trans
    (show _ ≤ 917506 by decide +kernel)

/-- A sum over the pairs that are not both even, taken apart. -/
theorem sum_mixed (n : ℕ) (f g : ℕ → ℕ) : ∑ p ∈ mixed n, f p.1 * g p.2 =
    (∑ r ∈ Icc 1 n with r % 2 = 1, f r) *
        (∑ s ∈ Icc 1 n with s % 2 = 1, g s + ∑ s ∈ Icc 1 n with ¬ s % 2 = 1, g s) +
      (∑ r ∈ Icc 1 n with ¬ r % 2 = 1, f r) * ∑ s ∈ Icc 1 n with s % 2 = 1, g s := by
  rw [sum_filter_add_sum_filter_not, sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product',
    ← sum_union]
  · refine sum_congr (ext fun p => ?_) fun _ _ => rfl
    simp only [mem_mixed, mem_union, mem_product, mem_filter, mem_Icc]
    omega
  · refine disjoint_left.mpr fun p h1 h2 => ?_
    simp only [mem_product, mem_filter] at h1 h2
    exact h2.1.2 h1.1.2

theorem all_le_sums (n : ℕ) : 2 * 10 ^ 18 * all n 1 1 ≤
    n ^ 2 * (18 * ∑ p ∈ mixed n, weight p.1 * weight p.2 +
      (∑ p ∈ mixed n, weightLog n p.1 * weight p.2 + ∑ p ∈ mixed n,
        weight p.1 * weightLog n p.2)) := by
  refine le_trans (Nat.mul_le_mul_left _ (all_le n)) ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have := mem_mixed.mp hp
  exact first_le (by omega) (by omega)

theorem all_small : 2 * 10 ^ 18 * all 65535 1 1 ≤ 65535 ^ 2 * 3598311247390430388552 := by
  have h := all_le_sums 65535
  have h1 := odd_weight
  have h2 := even_weight
  have h3 := odd_log
  have h4 := even_log
  rw [sum_mixed, sum_mixed, sum_mixed] at h
  generalize ∑ r ∈ Icc 1 65535 with r % 2 = 1, weight r = a at h h1
  generalize ∑ r ∈ Icc 1 65535 with ¬ r % 2 = 1, weight r = b at h h2
  generalize ∑ r ∈ Icc 1 65535 with r % 2 = 1, weightLog 65535 r = c at h h3
  generalize ∑ r ∈ Icc 1 65535 with ¬ r % 2 = 1, weightLog 65535 r = d at h h4
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  calc _ ≤ 18 * (6180375321 * (6180375321 + 5487220653) + 5487220653 * 6180375321) +
        (51141539824 * (6180375321 + 5487220653) + 40167132057 * 6180375321 +
          (6180375321 * (51141539824 + 40167132057) + 5487220653 * 51141539824)) := by gcongr
    _ = _ := by norm_num

/-! ## All pairs -/

theorem sum_range_succ_Icc (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (n + 1), f i = f 0 + ∑ i ∈ Icc 1 n, f i := by
  rw [show range (n + 1) = insert 0 (Icc 1 n) by
      ext i; simp only [mem_range, mem_insert, mem_Icc]; omega,
    sum_insert (by simp)]

/-- What the program costs on all pairs together. -/
theorem sum_cost_eq (n : ℕ) : ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), cost a b =
    5 * (n + 1) + 9 * n + 23 * n ^ 2 + 2 * n * ∑ x ∈ Icc 1 n, x.log2 + 2 * all n 1 1 := by
  have h1 : ∀ b, cost 0 b = 5 := fun b => by rw [cost]; rfl
  have h2 : ∀ a ∈ Icc 1 n, cost a 0 = 9 := fun a ha => by
    rw [mem_Icc] at ha; rw [cost, ite_eq_right (by omega), ite_eq_left rfl]
  have h3 : ∀ a b, cost a b = 5 + rounds a b := fun a b => by
    have : 5 ≤ cost a b := by rw [cost]; split_ifs <;> omega
    unfold rounds; omega
  have h4 := sum_square n
  rw [square, sum_product, sum_product] at h4
  rw [sum_range_succ_Icc, sum_congr rfl fun b _ => h1 b,
    sum_congr rfl fun a _ => sum_range_succ_Icc n (cost a), sum_add_distrib, sum_congr rfl h2,
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => h3 a b]
  simp only [sum_add_distrib, h4, round, sum_const, card_range, Nat.card_Icc, smul_eq_mul,
    Nat.add_sub_cancel, ← mul_sum]
  ring

/-- The average is below 3,650. -/
theorem sum_cost : ∑ a ∈ range 65536, ∑ b ∈ range 65536, cost a b ≤ 3650 * 65536 ^ 2 := by
  have h1 := sum_cost_eq 65535
  have h2 := all_small
  have h3 := sum_log
  norm_num at h1 h2 ⊢
  omega

/-- The mean over all pairs of numbers below `N`, from their sum. -/
theorem mean_pairs (N : ℕ) [NeZero N] (f : ℕ → ℕ → ℕ) {num den : ℕ} (hd : 0 < den)
    (h : (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, f a b) * den ≤ num * N ^ 2) :
    ∑' x : Fin N × Fin N, uniform (Fin N × Fin N) x * (f x.1 x.2 : ℝ≥0∞) ≤ (num : ℝ≥0∞) / den := by
  have h0 : ((N ^ 2 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (NeZero.ne N)
  simp only [uniform_apply, Fintype.card_prod, Fintype.card_fin, ← pow_two]
  rw [ENNReal.tsum_mul_left, tsum_fintype, ← Nat.cast_sum, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun (a : Fin N) _ => Fin.sum_univ_eq_sum_range (fun b => f a b) N,
    Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range N, f a b) N,
    ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _),
    ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hd.ne')) (.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast h

/-- A program that gives right answers within `f a b` steps is certified by the sum of `f`
over all pairs. -/
theorem certify {p : Program} (f : ℕ → ℕ → ℕ) {num den : ℕ} (hvalid : p.valid = true)
    (hsize : p.size ≤ 1000)
    (h : ∀ a b, a < 65536 → b < 65536 → p.Answers (args a b) fun d n => Correct a b d ∧ n ≤ f a b)
    (hd : 0 < den) (hs : (∑ a ∈ Finset.range 65536, ∑ b ∈ Finset.range 65536, f a b) * den ≤
      num * 65536 ^ 2) : Certified problem p num den :=
  problem.certify p (fun x => (f x.1 x.2 : ℝ≥0∞)) num den hvalid hsize trivial
    (fun x => (h x.1 x.2 x.1.isLt x.2.isLt).mono fun _ _ ⟨h1, h2⟩ => ⟨h1, by exact_mod_cast h2⟩)
    (mean_pairs 65536 f hd hs)

/-- The program takes at most 3,650 steps on average. -/
theorem certificate : Certified problem program 3650 1 :=
  certify cost (by decide +kernel) (by decide +kernel)
    (fun a b _ _ => (spec a b).mono fun _ _ ⟨h1, h2⟩ => ⟨h1, h2.le⟩)
    one_pos ((Nat.mul_one _).le.trans sum_cost)

end Submission
