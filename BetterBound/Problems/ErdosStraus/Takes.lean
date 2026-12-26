import BetterBound.Problems.ErdosStraus.Reference
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# How much `erdos-straus` does in all

With p = 4a - n and q = na, `den` goes through numbers that are p apart, and `num / den` is
q/p + q²/(p den). So the sums over b, and then over a, are sums of 1/x for numbers x that are
the same distance apart. A logarithm is at least as large as such a sum.
-/

open Real (log)

namespace BetterBound.Problems.ErdosStraus

/-- 1/x is at most what the logarithm grows by up to x, divided by the distance. -/
theorem inv_le_log {x p : ℝ} (hp : 0 < p) (hx : 0 < x) :
    1 / (x + p) ≤ (log (x + p) - log x) / p := by
  rw [← Real.log_div (by linarith) (by linarith), le_div_iff₀ hp]
  refine le_of_eq_of_le ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  field_simp; ring

/-- 7/10 is a little more than the natural logarithm of 2. -/
theorem log_le {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ k) : log x ≤ 7 / 10 * k := by
  calc log x ≤ log (2 ^ k) := Real.log_le_log hx h
    _ = k * log 2 := by rw [Real.log_pow]
    _ ≤ k * (7 / 10) := by gcongr; linarith [Real.log_two_lt_d9]
    _ = _ := by ring

/-! ## The sum over b -/

section
variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
include hp hq

/-- One b, whose `den` is `x`. -/
theorem num_div_den_le (b : ℕ) {x : ℝ} (hx : 0 < x) (h : (p : ℝ) * b - q = x) :
    ((q * b / (p * b - q) : ℕ) : ℝ) ≤ q / p * (1 + q * (1 / x)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : q ≤ p * b := by
    have : (q : ℝ) ≤ p * b := by linarith
    exact_mod_cast this
  refine Nat.cast_div_le.trans (le_of_eq ?_)
  have hb : (b : ℝ) = (x + q) / p := by field_simp; linarith
  rw [Nat.cast_sub h1]; push_cast; rw [h, hb]; field_simp

/-- From a b on whose `den` is `x + p`. -/
theorem takes_le_log (k : ℕ) : ∀ (b : ℕ) (x : ℝ), 0 < x → (p : ℝ) * b - q = x + p →
    (takes p q b k : ℝ) ≤ q / p * (k + q / p * (log (x + p * k) - log x)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  induction k with
  | zero => intro b x _ _; simp [takes]
  | succ k ih =>
    intro b x hx h
    have h1 := ih (b + 1) (x + p) (by linarith) (by push_cast; linarith)
    have h2 := num_div_den_le hp hq b (by linarith) h
    have h3 : (q : ℝ) * (1 / (x + p)) ≤ q / p * (log (x + p) - log x) := by
      calc _ ≤ q * ((log (x + p) - log x) / p) := by
            exact mul_le_mul_of_nonneg_left (inv_le_log hp0 hx) (by positivity)
        _ = _ := by ring
    have h4 : (q : ℝ) / p * (1 + q * (1 / (x + p))) ≤
        q / p * (1 + q / p * (log (x + p) - log x)) := by gcongr
    simp only [takes]
    push_cast
    rw [show x + p + (p : ℝ) * k = x + p * (k + 1) by ring] at h1
    linarith

/-- All b up to 2q/p. -/
theorem takes_le (k : ℕ) : ∀ b : ℕ, p * b ≤ q + p → p * (b + k) ≤ 2 * q + p →
    (takes p q b k : ℝ) ≤ q / p * (1 + q + q / p * (1 + log q)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlq : 0 ≤ log q := Real.log_natCast_nonneg q
  induction k with
  | zero => intro b _ _; simp only [takes, Nat.cast_zero]; positivity
  | succ k ih =>
    intro b h1 h2
    simp only [takes]
    by_cases h : p * b ≤ q
    · rw [Nat.sub_eq_zero_of_le h, Nat.div_zero, Nat.zero_add]
      exact ih (b + 1) (by rw [Nat.mul_succ]; omega) (by rwa [Nat.add_assoc, Nat.add_comm 1])
    · have h3 : (1 : ℝ) ≤ p * b - q := by
        have : (q + 1 : ℝ) ≤ p * b := by exact_mod_cast Nat.lt_of_not_le h
        linarith
      have h4 : (p : ℝ) * (b + k) ≤ 2 * q := by
        have : p * (b + k) + p ≤ 2 * q + p := by rwa [← Nat.mul_succ]
        exact_mod_cast Nat.le_of_add_le_add_right this
      have h5 := takes_le_log hp hq k (b + 1) (p * b - q) (by linarith) (by push_cast; ring)
      have h6 := num_div_den_le hp hq b (by linarith) rfl
      have h7 : (k : ℝ) ≤ q / p := by
        rw [le_div_iff₀ hp0]; nlinarith
      have h8 : log ((p : ℝ) * b - q + p * k) - log (p * b - q) ≤ log q := by
        have := Real.log_le_log (show 0 < (p : ℝ) * b - q + p * k by positivity)
          (show (p : ℝ) * b - q + p * k ≤ q by linarith)
        linarith [Real.log_nonneg h3]
      have h9 : 1 / ((p : ℝ) * b - q) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact h3
      push_cast
      calc _ ≤ (q : ℝ) / p * (1 + q * (1 / (p * b - q))) + q / p * (k + q / p *
            (log (p * b - q + p * k) - log (p * b - q))) := add_le_add h6 h5
        _ ≤ (q : ℝ) / p * (1 + q * 1) + q / p * (q / p + q / p * log q) := by gcongr
        _ = _ := by ring

end

/-! ## The sum over a -/

/-- The sum of `A + B p + C / p + D / p²` over all a up to n with p = 4a - n above 0. -/
theorem sumFrom_le {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h0 : ∀ a, 4 * a ≤ n → f a = 0)
    (h1 : ∀ (a : ℕ) (p : ℝ), a ≤ n → 0 < p → 4 * (a : ℝ) - n = p →
      (f a : ℝ) ≤ A + B * p + C * (1 / p) + D * (1 / p ^ 2)) :
    (sumFrom f 1 n : ℝ) ≤ A * (3 * n / 4 + 1) + B * (9 * n ^ 2 / 8 + 3 * n / 2 + 4) +
      C * (1 + log (3 * n) / 4) + D * (5 / 4) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- from an a on that is not the first with p above 0
  have later (k : ℕ) : ∀ (a : ℕ) (x : ℝ), a + k ≤ n + 1 → 0 < x →
      4 * (a : ℝ) - n = x + 4 →
      (sumFrom f a k : ℝ) ≤ A * k + B * (((x + 4 * k) ^ 2 - x ^ 2) / 8 + 2 * k) +
        C * ((log (x + 4 * k) - log x) / 4) + D * ((1 / x - 1 / (x + 4 * k)) / 4) := by
    induction k with
    | zero => intro a x _ _ _; simp [sumFrom]
    | succ k ih =>
      intro a x ha hx h
      have h2 := ih (a + 1) (x + 4) (by omega) (by linarith) (by push_cast; linarith)
      have h3 := h1 a (x + 4) (by omega) (by linarith) h
      have h4 := mul_le_mul_of_nonneg_left (inv_le_log (p := 4) (by norm_num) hx) hC
      have h5 : 1 / (x + 4) ^ 2 ≤ (1 / x - 1 / (x + 4)) / 4 := by
        rw [div_sub_div _ _ hx.ne' (by linarith), div_div, div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 hD
      simp only [sumFrom]
      push_cast
      rw [show x + 4 + 4 * (k : ℝ) = x + 4 * (k + 1) by ring] at h2
      linarith
  have h2 : 0 ≤ log (3 * n) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  -- all a
  have all (k : ℕ) : ∀ a : ℕ, 4 * a ≤ n + 4 → a + k = n + 1 →
      (sumFrom f a k : ℝ) ≤ A * (3 * n / 4 + 1) + B * (9 * n ^ 2 / 8 + 3 * n / 2 + 4) +
        C * (1 + log (3 * n) / 4) + D * (5 / 4) := by
    induction k with
    | zero => intro a _ _; simp only [sumFrom, Nat.cast_zero]; positivity
    | succ k ih =>
      intro a h3 h4
      simp only [sumFrom]
      by_cases h : 4 * a ≤ n
      · rw [h0 a h, Nat.zero_add]; exact ih (a + 1) (by omega) (by omega)
      · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le h)
        have hk : (k : ℝ) = n - a := by
          have : (a : ℝ) + (k + 1) = n + 1 := by exact_mod_cast h4
          linarith
        have hx : 4 * (a : ℝ) - n = p + 1 := by
          have : (4 * a : ℝ) = n + p + 1 := by exact_mod_cast hp
          linarith
        have hx4 : (p : ℝ) + 1 ≤ 4 := by exact_mod_cast (by omega : p + 1 ≤ 4)
        have hx1 : (1 : ℝ) ≤ p + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
        generalize (p : ℝ) + 1 = x at hx hx4 hx1
        have h5 := later k (a + 1) x (by omega) (by linarith) (by push_cast; linarith)
        have h6 := h1 a x (by omega) (by linarith) hx
        have h7 : x + 4 * (k : ℝ) = 3 * n := by linarith
        rw [h7] at h5
        have h8 : 1 / x ≤ 1 := by rw [div_le_one (by linarith)]; exact hx1
        have h9 : 1 / x ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        have h10 := Real.log_nonneg hx1
        have h11 : 0 ≤ 1 / (3 * (n : ℝ)) := by positivity
        have h12 : (k : ℝ) ≤ 3 * n / 4 := by linarith
        push_cast
        calc _ ≤ _ := add_le_add h6 h5
          _ = A * (1 + k) + B * (x + ((3 * n) ^ 2 - x ^ 2) / 8 + 2 * k) +
              C * (1 / x + (log (3 * n) - log x) / 4) +
              D * (1 / x ^ 2 + (1 / x - 1 / (3 * n)) / 4) := by ring
          _ ≤ _ := by
              gcongr ?_ + ?_ + ?_ + ?_ <;> refine mul_le_mul_of_nonneg_left ?_ (by assumption)
              · linarith
              · nlinarith
              · linarith
              · linarith
  exact all n 1 (by omega) (by omega)

variable {n : ℕ} (hn : 0 < n)
include hn

theorem log_le_of_pos : log (3 * n) ≤ 7 / 10 * (n.log2 + 3 : ℕ) := by
  have h1 : (n : ℝ) ≤ 2 ^ (n.log2 + 1) := by exact_mod_cast n.lt_log2_self.le
  refine log_le (by positivity) ?_
  rw [show n.log2 + 3 = n.log2 + 1 + 2 by ring, pow_add]; linarith

/-- 6400 times all of `tries`. -/
theorem allTries_le : 6400 * sumFrom (triesAt n) 1 n ≤
    800 * n * (3 * n + 4) + 80 * n ^ 2 * (61 + 7 * n.log2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sumFrom_le hn (triesAt n) (A := n / 2) (B := 0) (C := n ^ 2 / 2) (D := 0)
    (by positivity) le_rfl (by positivity) le_rfl
    (fun a ha => by simp [triesAt, tries, Nat.sub_eq_zero_of_le ha])
    (fun a p han hp ha => by
      have h1 : n ≤ 4 * a := by
        have : (n : ℝ) ≤ 4 * a := by linarith
        exact_mod_cast this
      refine Nat.cast_div_le.trans (le_of_eq ?_)
      push_cast [Nat.cast_sub h1]
      rw [ha, show (a : ℝ) = (p + n) / 4 by linarith]; field_simp; ring)
  have h1 := log_le_of_pos hn
  push_cast at h1
  have h2 : (6400 * sumFrom (triesAt n) 1 n : ℝ) ≤
      800 * n * (3 * n + 4) + 80 * n ^ 2 * (61 + 7 * n.log2) := by
    have h3 : (n : ℝ) ^ 2 / 2 * (1 + log (3 * n) / 4) ≤
      n ^ 2 / 2 * (1 + 7 / 10 * (n.log2 + 3) / 4) := by gcongr
    linarith
  exact_mod_cast h2

/-- 6400 times all of `takes`. -/
theorem allTakes_le : 6400 * sumFrom (takesAt n) 1 n ≤
    (3 * n + 4) * (400 * n + 200 * n ^ 3 + 20 * n ^ 2 * (12 + 7 * n.log2)) +
      50 * n ^ 2 * (9 * n ^ 2 + 12 * n + 32) +
      (61 + 7 * n.log2) * (40 * n ^ 2 + 10 * n ^ 4 + 4 * n ^ 3 * (12 + 7 * n.log2)) +
      100 * n ^ 4 * (12 + 7 * n.log2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let μ : ℝ := (12 + 7 * n.log2) / 5
  have hμ : 0 ≤ μ := by positivity
  have h := sumFrom_le hn (takesAt n) (A := n / 4 + n ^ 3 / 8 + n ^ 2 * μ / 16)
    (B := n ^ 2 / 16) (C := n ^ 2 / 4 + n ^ 4 / 16 + n ^ 3 * μ / 8) (D := n ^ 4 * μ / 16)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (fun a ha => by simp [takesAt, triesAt, tries, takes, Nat.sub_eq_zero_of_le ha])
    (fun a p han hp ha => by
      have h1 : n < 4 * a := by
        have : (n : ℝ) < 4 * a := by linarith
        exact_mod_cast this
      have hq : 0 < n * a := Nat.mul_pos hn (by omega)
      have h2 := takes_le (p := 4 * a - n) (by omega) hq (triesAt n a) 1 (by omega) (by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        exact Nat.add_le_add_right (Nat.mul_div_le _ _) _)
      have h3 : log (n * a : ℕ) ≤ μ - 1 := by
        have h4 : ((n * a : ℕ) : ℝ) ≤ 2 ^ (2 * (n.log2 + 1)) := by
          rw [two_mul, pow_add]
          exact_mod_cast Nat.mul_le_mul n.lt_log2_self.le (han.trans n.lt_log2_self.le)
        refine (log_le (by exact_mod_cast hq) h4).trans (le_of_eq ?_)
        simp only [μ]; push_cast; ring
      have h4 : ((4 * a - n : ℕ) : ℝ) = p := by rw [Nat.cast_sub h1.le]; push_cast; exact ha
      rw [h4] at h2
      refine h2.trans ?_
      calc _ ≤ ((n * a : ℕ) : ℝ) / p * (1 + (n * a : ℕ) + (n * a : ℕ) / p * μ) := by
            gcongr; linarith
        _ = _ := by
            push_cast; rw [show (a : ℝ) = (p + n) / 4 by linarith]; field_simp; ring)
  have h1 := log_le_of_pos hn
  push_cast at h1
  have h2 : (n ^ 2 / 4 + n ^ 4 / 16 + n ^ 3 * μ / 8) * (1 + log (3 * n) / 4) ≤
      (n ^ 2 / 4 + n ^ 4 / 16 + n ^ 3 * μ / 8) * (1 + 7 / 10 * (n.log2 + 3) / 4) := by gcongr
  have h3 := h.trans (add_le_add_left (add_le_add_right h2 _) _)
  have h4 : (6400 * sumFrom (takesAt n) 1 n : ℝ) ≤
      (3 * n + 4) * (400 * n + 200 * n ^ 3 + 20 * n ^ 2 * (12 + 7 * n.log2)) +
        50 * n ^ 2 * (9 * n ^ 2 + 12 * n + 32) +
        (61 + 7 * n.log2) * (40 * n ^ 2 + 10 * n ^ 4 + 4 * n ^ 3 * (12 + 7 * n.log2)) +
        100 * n ^ 4 * (12 + 7 * n.log2) := by
    refine (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans (le_of_eq ?_)
    simp only [μ]; ring
  exact_mod_cast h4

end BetterBound.Problems.ErdosStraus
