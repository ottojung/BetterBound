import BetterBound.Problems.Prime
import BetterBound.Certify
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Defs

/-! # The starting program for `prime`

It tries every number from 2 up to n - 1 and stops at the first that divides n. To see
whether d divides n, it takes d away again and again.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.Prime

namespace Submission

section

def program : Program := scheme_file! "program.scm"

/-- `v` answers the question `q`: `#t` if it is so, and `#f` if not. -/
def Says (v : Val) (q : Prop) : Prop := ∃ b, v = .bool b ∧ (b = true ↔ q)

theorem says_true {q : Prop} (h : q) : Says (.bool true) q := ⟨_, rfl, by simpa using h⟩
theorem says_false {q : Prop} (h : ¬ q) : Says (.bool false) q := ⟨_, rfl, by simpa using h⟩

/-- What it costs to take a number away once, when all numbers are at most `n`. -/
def perTake (n : Nat) : Nat := 10 + 2 * n.log2

/-- What it costs to try a number, besides taking it away. -/
def perTry (n : Nat) : Nat := 20 + 3 * n.log2

/-- How often numbers are taken away from `n` when `k` of them are tried, from `d` on. -/
def takes (n d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => n / d + takes n (d + 1) k

variable {H : Heap}

theorem divides_spec (n d r t : Nat) (hd : 0 < d) (hr : r ≤ n) :
    Calls program 0 [.int d, .int r] ⟨H, t⟩ fun v s =>
      v = .bool (d ∣ r) ∧ s.heap = H ∧ s.steps ≤ t + r / d * perTake n + n.log2 + 7 := by
  induction r using Nat.strongRecOn generalizing t with
  | _ r ih =>
    have h1 : shorter r d ≤ n.log2 := shorter_log (by omega)
    enter
    split
    · next h =>
      refine ⟨?_, by omega⟩
      by_cases h0 : r = 0
      · simp [h0]
      · simp [h0, Nat.not_dvd_of_pos_of_lt (by omega) h]
    · next h =>
      have h2 : longest r d (r - d) ≤ n.log2 := longest_log (by omega) (by omega) (by omega)
      have h3 : (r / d) * perTake n = (r - d) / d * perTake n + (10 + 2 * n.log2) := by
        rw [Nat.div_eq_sub_div hd (by omega)]; exact Nat.succ_mul ..
      rw [show (r : Int) - d = (r - d : Nat) by omega] at h2 ⊢
      refine (ih (r - d) (by omega) _ (by omega)).mono fun v s ⟨h4, h5, h6⟩ => ⟨?_, h5, by omega⟩
      rw [h4]; congr 2
      exact propext (Nat.dvd_sub_iff_left (by omega) (Nat.dvd_refl d))

theorem no_divisor_spec (n k d t : Nat) (hk : d + k = n) (hd : 0 < d) :
    Calls program 1 [.int n, .int d] ⟨H, t⟩ fun v s =>
      Says v (∀ e, d ≤ e → e < n → ¬ e ∣ n) ∧ s.heap = H ∧
        s.steps ≤ t + k * perTry n + takes n d k * perTake n + n.log2 + 5 := by
  have h1 : shorter d n ≤ n.log2 := shorter_log (by omega)
  induction k generalizing d t with
  | zero =>
    enter
    rw [ite_eq_left (by omega)]
    exact ⟨says_true fun e _ _ => by omega, by omega⟩
  | succ k ih =>
    have h2 : longest d 1 (d + 1 : Nat) ≤ n.log2 := longest_log (by omega) (by omega) (by omega)
    have h3 : (k + 1) * perTry n = k * perTry n + (20 + 3 * n.log2) := Nat.succ_mul ..
    have h4 : takes n d (k + 1) * perTake n = n / d * perTake n + takes n (d + 1) k * perTake n :=
      Nat.add_mul ..
    enter
    rw [ite_eq_right (by omega)]
    refine (divides_spec n d n _ hd (Nat.le_refl n)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h5⟩
    step
    simp only at h5
    split
    · next h => exact ⟨says_false fun h' => h' d (Nat.le_refl d) (by omega) h, by omega⟩
    · next h =>
      refine (ih (d + 1) _ (by omega) (by omega) (shorter_log (by omega))).mono
        fun v s ⟨⟨b, h6, h7⟩, h8, h9⟩ => ⟨⟨b, h6, h7.trans ?_⟩, h8, by omega⟩
      refine ⟨fun h' e he hn => ?_, fun h' e he hn => h' e (by omega) hn⟩
      by_cases h0 : e = d
      · exact h0 ▸ h
      · exact h' e (by omega) hn

/-- Trying the numbers from 2 up to `n - 1` is enough. -/
theorem isPrime_iff_none {n : Nat} (h2 : 2 ≤ n) :
    (∀ e, 2 ≤ e → e < n → ¬ e ∣ n) ↔ IsPrime n := by
  refine ⟨fun h => ⟨h2, fun e he => ?_⟩, fun h e h1 hn he => ?_⟩
  · have hle := Nat.le_of_dvd (by omega) he
    have h0 := Nat.pos_of_dvd_of_pos he (by omega)
    have := h e
    by_cases h1 : e = 1
    · exact .inl h1
    · by_cases h2 : e = n
      · exact .inr h2
      · exact absurd he (this (by omega) (by omega))
  · rcases h.2 e he with h | h <;> omega

/-- What the program costs on `n`. -/
def cost (n : Nat) : Nat := n * perTry n + takes n 2 (n - 2) * perTake n

/-- What a call of the program does, in any program that starts with it. -/
theorem prime_spec (n t : Nat) :
    Calls program 2 [.int n] ⟨H, t⟩ fun v s =>
      Says v (IsPrime n) ∧ s.heap = H ∧ s.steps ≤ t + cost n + 12 := by
  have h1 : shorter n 2 ≤ 1 := shorter_le (by omega)
  enter
  split
  · next h => exact ⟨says_false fun h' => by have := h'.1; omega, by omega⟩
  · next h =>
    have h2 : (n - 2) * perTry n + 2 * perTry n = n * perTry n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    refine (no_divisor_spec n (n - 2) 2 _ (by omega) (by omega)).mono
      fun v s ⟨⟨b, h3, h4⟩, h5, h6⟩ => ⟨⟨b, h3, h4.trans (isPrime_iff_none (by omega))⟩, h5, ?_⟩
    simp only [cost, perTry] at h2 h6 ⊢
    omega

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : program.Answers (args n) fun d k => Correct n d ∧ k ≤ cost n + 12 := by
  simp only [Program.Answers, args, putAll, Data.put]
  exact (prime_spec n 0).mono fun v s ⟨⟨b, h1, h2⟩, _, h3⟩ =>
    ⟨.bool b, h1, Data.says_bool h2, by omega⟩

end

/-!
# How often `prime` takes a number away

For a number d it is n / d times, and 1/2 + 1/3 + ... + 1/n is at most the natural
logarithm of n.
-/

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

/-- The task's primes are Mathlib's. -/
theorem isPrime_iff (n : ℕ) : IsPrime n ↔ Nat.Prime n := by
  rw [Nat.prime_def]
  rfl

/-- The size of an input, which decides how likely it is. -/
def size (n : problem.Input) : ℕ := n

theorem sizedBy : SizedBy problem size 1000000 := sizedBy_nat 1000000

/-- Ten times the program's bound, with a polynomial for each power of the logarithm. -/
theorem bound (n : ℕ) : 10 * (cost n + 12) ≤
    Lists.logsAt [[120, 270], [0, 114], [0, 14]] n (1 * n + 0).log2 := by
  simp only [Lists.logsAt, Lists.polyAt, one_mul, add_zero, mul_zero, zero_add]
  linarith [cost_le (le_refl n.log2)]

/-- The program takes at most 879,854,574 steps on average. -/
theorem certificate : Certified problem program 879854574 1 :=
  sizedBy.certify_logs 10 [[120, 270], [0, 114], [0, 14]] 1 0 20 (by decide +kernel)
    (by decide +kernel) trivial
    (fun n => (spec n).mono fun _ _ ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left 10 h2) (bound n)⟩)
    (by decide +kernel)

end Submission
