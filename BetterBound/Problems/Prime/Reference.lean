import BetterBound.Reader
import BetterBound.Problems.Prime.Task

/-!
# The reference program for `prime`

It tries every number from 2 up to n - 1 and stops at the first that divides n. To see
whether d divides n, it takes d away again and again. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Prime

/-- The reference program. -/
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

end BetterBound.Problems.Prime
