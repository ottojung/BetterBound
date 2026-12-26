import BetterBound.Problems.Extend
import BetterBound.Problems.Goldbach.Task
import BetterBound.Problems.Prime.Reference

/-!
# The reference program for `goldbach`

It takes one even number after another. For each it tries all pairs of numbers from 2 on with
that sum, until it finds two primes. It tests primes with the reference program for `prime`,
whose procedures come first here too. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Goldbach

open Prime (IsPrime Says says_true says_false cost prime_spec)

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
      (no-divisor? n 2)))

; are p and q both prime, or p + 1 and q - 1, or p + 2 and q - 2, ...?
(define (two-primes? p q)
  (if (< q 2)
      #f
      (if (if (prime p) (prime q) #f)
          #t
          (two-primes? (+ p 1) (- q 1)))))

; is every even number from n up to m the sum of two primes?
(define (evens? n m)
  (if (< m n)
      #t
      (if (two-primes? 2 (- n 2))
          (evens? (+ n 2) m)
          #f)))

(define (goldbach m)
  (evens? 4 m))"

theorem startsWith : reference.StartsWith Prime.reference :=
  Program.startsWith_append Prime.reference (reference.drop 3)

variable {H : Heap}

/-- What a call of `prime` does. -/
theorem prime_call (n t : Nat) :
    Calls reference 2 [.int n] ⟨H, t⟩ fun v s =>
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
    Calls reference 3 [.int p, .int q] ⟨H, t⟩ fun v s =>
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
        Calls reference 3 [.int (p + 1 : Nat), .int q] ⟨H, t'⟩ fun v s =>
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
    Calls reference 4 [.int n, .int m] ⟨H, t⟩ fun v s =>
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
    reference.Answers (args m) fun d n =>
      Correct m d ∧ n ≤ m / 2 * perEven m T + (m + 2).log2 + 6 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  exact (evens_spec m T hT (m / 2) 4 _ (by omega) (by omega) rfl).mono
    fun v s ⟨⟨b, h1, h2⟩, h3⟩ => ⟨.bool b, h1, Data.says_bool h2, by omega⟩

end BetterBound.Problems.Goldbach
