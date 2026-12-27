import BetterBound.Problems.Goldbach
import BetterBound.Problems.Prime.Task
import BetterBound.Certify
import BetterBound.Library.Extend
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The starting program for `goldbach`

It takes one even number after another. For each it tries all pairs of numbers from 2 on with
that sum, until it finds two primes. It tests primes with the reference program for `prime`,
whose procedures come first here too.
-/

open BetterBound BetterBound.Problems

namespace Submission

/-! ## The procedures of `prime`, which this program starts with -/

namespace Prime

open BetterBound.Problems.Prime

section

/-- The program. -/
def reference : Program := scheme! "
; does d divide n? take d away until less than d is left
(define (divides? d n)
  (if (< n d)
      (= n 0)
      (divides? d (- n d))))

; does no number from d up to n - 1 divide n?
(define (no-divisor? n d)
  (if (= d n)
      #t
      (if (divides? d n)
          #f
          (no-divisor? n (+ d 1)))))

(define (prime n)
  (if (< n 2)
      #f
      (no-divisor? n 2)))"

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
    Calls reference 0 [.int d, .int r] ⟨H, t⟩ fun v s =>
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
    Calls reference 1 [.int n, .int d] ⟨H, t⟩ fun v s =>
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
    Calls reference 2 [.int n] ⟨H, t⟩ fun v s =>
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
theorem spec (n : Nat) : reference.Answers (args n) fun d k => Correct n d ∧ k ≤ cost n + 12 := by
  simp only [Program.Answers, args, putAll, Data.put]
  exact (prime_spec n 0).mono fun v s ⟨⟨b, h1, h2⟩, _, h3⟩ =>
    ⟨.bool b, h1, Data.says_bool h2, by omega⟩

end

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

end Prime

open BetterBound.Problems.Goldbach

section

open Submission.Prime (Says says_true says_false cost prime_spec)
open BetterBound.Problems.Prime (IsPrime)

def program : Program := scheme_file! "program.scm"

theorem startsWith : program.StartsWith Prime.reference :=
  Program.startsWith_append Prime.reference (program.drop 3)

variable {H : Heap}

/-- What a call of `prime` does. -/
theorem prime_call (n t : Nat) :
    Calls program 2 [.int n] ⟨H, t⟩ fun v s =>
      Says v (IsPrime n) ∧ s.heap = H ∧ s.steps ≤ t + cost n + 12 :=
  (prime_spec n t).startsWith startsWith

/-- What a pair costs, when `prime` costs at most `T` for both its numbers. The numbers
are at most `m`. -/
def perPair (m T : Nat) : Nat := T + 41 + 2 * (m + 2).log2

/-- What an even number costs. -/
def perEven (m T : Nat) : Nat := m * perPair m T + 19 + 3 * (m + 2).log2

/-- The pairs from `(p, q)` on: `(p, q)`, `(p + 1, q - 1)`, and so on. -/
theorem two_primes_spec (m T : Nat) (hT : ∀ p q, p + q ≤ m → cost p + cost q ≤ T)
    (q p t : Nat) (hm : p + q ≤ m) :
    Calls program 3 [.int p, .int q] ⟨H, t⟩ fun v s =>
      Says v (∃ a b, p ≤ a ∧ a + b = p + q ∧ IsPrime a ∧ IsPrime b) ∧ s.heap = H ∧
        s.steps ≤ t + q * perPair m T + 5 := by
  have h1 : shorter q 2 ≤ 1 := shorter_le (by omega)
  induction q generalizing p t with
  | zero =>
    enter
    rw [ite_eq_left (by omega)]
    exact ⟨says_false fun ⟨a, b, h2, h3, h4, h5⟩ => by have := h5.1; omega, by omega⟩
  | succ q ih =>
    have h2 : longest p 1 (p + 1 : Nat) ≤ (m + 2).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h3 : longest (q + 1 : Nat) 1 q ≤ (m + 2).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h4 : (q + 1) * perPair m T = q * perPair m T + (T + 41 + 2 * (m + 2).log2) :=
      Nat.succ_mul ..
    have h5 := hT p (q + 1) hm
    -- a pair that is not good: go on
    have next (t' : Nat) (ht : t' ≤ t + T + 41 + 2 * (m + 2).log2)
        (h : ¬ (IsPrime p ∧ IsPrime (q + 1))) :
        Calls program 3 [.int (p + 1 : Nat), .int q] ⟨H, t'⟩ fun v s =>
          Says v (∃ a b, p ≤ a ∧ a + b = p + (q + 1) ∧ IsPrime a ∧ IsPrime b) ∧ s.heap = H ∧
            s.steps ≤ t + ((q + 1) * perPair m T + 5) := by
      refine (ih (p + 1) t' (by omega) (shorter_le (by omega))).mono
        fun v s ⟨⟨b, h6, h7⟩, h8, h9⟩ => ⟨⟨b, h6, h7.trans ⟨?_, ?_⟩⟩, h8, by omega⟩
      · rintro ⟨a, b, h1, h2, h3⟩; exact ⟨a, b, by omega, by omega, h3⟩
      · rintro ⟨a, b, h1, h2, h3, h4⟩
        by_cases h0 : a = p
        · subst h0; rw [show b = q + 1 by omega] at h4; exact absurd ⟨h3, h4⟩ h
        · exact ⟨a, b, by omega, by omega, h3, h4⟩
    enter
    split
    · next h =>
      exact ⟨says_false fun ⟨a, b, _, h3, h4, h5⟩ => by
        have := h5.1; have := h4.1; omega, by omega⟩
    refine (prime_call p _).mono ?_
    rintro _ ⟨_, _⟩ ⟨⟨b, rfl, hb⟩, rfl, h6⟩
    simp only at h6
    cases b with
    | false => step; exact next _ (by omega) fun h => by simpa using hb.mpr h.1
    | true =>
      step
      refine (prime_call (q + 1) _).mono ?_
      rintro _ ⟨_, _⟩ ⟨⟨c, rfl, hc⟩, rfl, h7⟩
      simp only at h7
      cases c with
      | false => step; exact next _ (by omega) fun h => by simpa using hc.mpr h.2
      | true =>
        step
        exact ⟨says_true ⟨p, q + 1, Nat.le_refl p, rfl, hb.mp rfl, hc.mp rfl⟩, by omega⟩

/-- A sum of two primes has a pair whose first number is 2 or more. -/
theorem sumOfTwoPrimes_iff {n : Nat} (hn : 2 ≤ n) :
    (∃ p q, 2 ≤ p ∧ p + q = 2 + (n - 2) ∧ IsPrime p ∧ IsPrime q) ↔ SumOfTwoPrimes n := by
  constructor
  · rintro ⟨p, q, -, h, hp, hq⟩; exact ⟨p, q, hp, hq, by omega⟩
  · rintro ⟨p, q, hp, hq, h⟩; exact ⟨p, q, hp.1, by omega, hp, hq⟩

/-- The even numbers from `n` on, of which at most `k` are not above `m`. -/
theorem evens_spec (m T : Nat) (hT : ∀ p q, p + q ≤ m → cost p + cost q ≤ T)
    (k n t : Nat) (hk : m < n + 2 * k) (hn : 4 ≤ n) (h2 : n % 2 = 0) :
    Calls program 4 [.int n, .int m] ⟨H, t⟩ fun v s =>
      Says v (∀ e, n ≤ e → e ≤ m → e % 2 = 0 → SumOfTwoPrimes e) ∧
        s.steps ≤ t + k * perEven m T + (m + 2).log2 + 5 := by
  have h1 : shorter m n ≤ (m + 2).log2 := shorter_log (by omega)
  induction k generalizing n t with
  | zero =>
    enter
    rw [ite_eq_left (by omega)]
    exact ⟨says_true fun e _ _ => by omega, by omega⟩
  | succ k ih =>
    have h3 : (k + 1) * perEven m T =
      k * perEven m T + (m * perPair m T + 19 + 3 * (m + 2).log2) := Nat.succ_mul ..
    enter
    split
    · next h => exact ⟨says_true fun e _ _ => by omega, by omega⟩
    · next h =>
      have h4 : longest n 2 (n - 2) ≤ (m + 2).log2 := longest_log (by omega) (by omega) (by omega)
      have h5 : longest n 2 (n + 2 : Nat) ≤ (m + 2).log2 :=
        longest_log (by omega) (by omega) (by omega)
      have h6 : (n - 2) * perPair m T ≤ m * perPair m T := Nat.mul_le_mul_right _ (by omega)
      rw [show (n : Int) - 2 = (n - 2 : Nat) by omega] at h4 ⊢
      refine (two_primes_spec m T hT (n - 2) 2 _ (by omega)).mono ?_
      rintro _ ⟨_, _⟩ ⟨⟨b, rfl, hb⟩, rfl, h7⟩
      have hb := hb.trans (sumOfTwoPrimes_iff (by omega))
      simp only at h7
      cases b with
      | false =>
        step
        exact ⟨says_false fun h' => by
          simpa using hb.mpr (h' n (Nat.le_refl n) (by omega) h2), by omega⟩
      | true =>
        step
        refine (ih (n + 2) _ (by omega) (by omega) (by omega) (shorter_log (by omega))).mono
          fun v s ⟨⟨b, h8, h9⟩, h10⟩ => ⟨⟨b, h8, h9.trans ⟨?_, ?_⟩⟩, by omega⟩
        · intro h' e h11 h12 h13
          by_cases h0 : e = n
          · exact h0 ▸ hb.mp rfl
          · exact h' e (by omega) h12 h13
        · exact fun h' e h11 => h' e (by omega)

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (m T : Nat) (hT : ∀ p q, p + q ≤ m → cost p + cost q ≤ T) :
    program.Answers (args m) fun d n =>
      Correct m d ∧ n ≤ m / 2 * perEven m T + (m + 2).log2 + 6 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  exact (evens_spec m T hT (m / 2) 4 _ (by omega) (by omega) rfl).mono
    fun v s ⟨⟨b, h1, h2⟩, h3⟩ => ⟨.bool b, h1, Data.says_bool h2, by omega⟩

end

open Submission.Prime (cost cost_le)

/-- The size of an input, which decides how likely it is. -/
def size (m : problem.Input) : ℕ := m

theorem sizedBy : SizedBy problem size 1000000000000 := sizedBy_nat 1000000000000

/-- What testing two numbers with sum at most `m` costs at most. -/
def testCost (m : ℕ) : ℕ := m * (270 + (m + 2).log2 * (114 + (m + 2).log2 * 14)) / 10

theorem cost_add_le (m p q : ℕ) (h : p + q ≤ m) : cost p + cost q ≤ testCost m := by
  have hp := cost_le (log2_mono (show p ≤ m + 2 by omega))
  have hq := cost_le (log2_mono (show q ≤ m + 2 by omega))
  rw [testCost, Nat.le_div_iff_mul_le (by norm_num)]
  calc (cost p + cost q) * 10 = 10 * cost p + 10 * cost q := by ring
    _ ≤ (p + q) * (270 + (m + 2).log2 * (114 + (m + 2).log2 * 14)) := by rw [Nat.add_mul]; gcongr
    _ ≤ _ := by gcongr

/-- Twenty times the program's bound, with a polynomial for each power of the logarithm. -/
theorem bound (m : ℕ) : 20 * (m / 2 * perEven m (testCost m) + (m + 2).log2 + 6) ≤
    Lists.logsAt [[120, 190, 410, 270], [20, 30, 20, 114], [0, 0, 0, 14]] m
      (1 * m + 2).log2 := by
  simp only [Lists.logsAt, Lists.polyAt, one_mul, add_zero, mul_zero, zero_add,
    perEven, perPair]
  have h1 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have h2 : 10 * testCost m ≤ m * (270 + (m + 2).log2 * (114 + (m + 2).log2 * 14)) :=
    Nat.mul_div_le _ 10
  generalize (m + 2).log2 = l at *
  generalize testCost m = T at *
  calc _ = 2 * (m / 2) * (m * (10 * T) + m * (410 + 20 * l) + 190 + 30 * l) + 20 * l + 120 := by
        ring
    _ ≤ m * (m * (m * (270 + l * (114 + l * 14))) + m * (410 + 20 * l) + 190 + 30 * l) + 20 * l +
        120 := by gcongr
    _ = _ := by ring

/-- The program takes at most about 9 · 10³⁹ steps on average. -/
theorem certificate :
    Certified problem program 8859760670084051382054705755828454731622 1 :=
  sizedBy.certify_logs 20 [[120, 190, 410, 270], [20, 30, 20, 114], [0, 0, 0, 14]] 1 2 41
    (by decide +kernel) (by decide +kernel) trivial
    (fun m => (spec m (testCost m) (cost_add_le m)).mono fun _ _ ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left 20 h2) (bound m)⟩)
    (by decide +kernel)

end Submission
