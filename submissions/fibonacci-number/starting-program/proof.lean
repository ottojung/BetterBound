import BetterBound.Problems.FibonacciNumber
import BetterBound.Certify
import BetterBound.Library.Counting

/-! # The starting program for `fibonacci-number`

It keeps two neighbouring Fibonacci numbers and moves both one place on, n times.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.FibonacciNumber

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem fib_add (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl

/-- Ten places on, a Fibonacci number has at most seven more binary digits. -/
theorem fib_tens (q : Nat) : fib (10 * q) ≤ 2 ^ (7 * q) * 2 ∧ fib (10 * q + 1) ≤ 2 ^ (7 * q) * 3 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have e : 2 ^ (7 * (q + 1)) = 128 * 2 ^ (7 * q) := by
      rw [show 7 * (q + 1) = 7 * q + 7 by omega, Nat.pow_add]; omega
    have h (r : Nat) := fib_add (10 * q + r)
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
    have := h 6; have := h 7; have := h 8; have := h 9
    rw [e, show 10 * (q + 1) = 10 * q + 10 by omega]
    simp only [Nat.add_assoc, Nat.add_zero, Nat.reduceAdd] at *
    omega

/-- The number of binary digits of a Fibonacci number. -/
theorem fib_log (i : Nat) : 10 * (fib i).log2 ≤ 7 * i + 10 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 10 ∧ i = 10 * q + r := ⟨i / 10, i % 10, by omega, by omega⟩
  obtain ⟨h1, h2⟩ := fib_tens q
  have h (r : Nat) := fib_add (10 * q + r)
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
  have := h 6; have := h 7
  simp only [Nat.add_assoc, Nat.add_zero, Nat.reduceAdd] at *
  have key (k : Nat) (hk : fib (10 * q + r) < 2 ^ (7 * q) * 2 ^ (k + 1)) :
      (fib (10 * q + r)).log2 ≤ 7 * q + k := by
    by_cases h0 : fib (10 * q + r) = 0
    · rw [h0]; exact Nat.zero_le _
    · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr (by rwa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.pow_add]))
  have hp := Nat.two_pow_pos (7 * q)
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  · have := key 1 (by simp only [Nat.add_zero]; omega); omega
  · have := key 1 (by omega); omega
  · have := key 2 (by omega); omega
  · have := key 3 (by omega); omega
  · have := key 3 (by omega); omega
  · have := key 4 (by omega); omega
  · have := key 5 (by omega); omega
  · have := key 5 (by omega); omega
  · have := key 6 (by omega); omega
  · have := key 7 (by omega); omega

theorem fib_mono {i j : Nat} (h : i ≤ j) : fib i ≤ fib j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    refine Nat.le_trans ih ?_
    cases j with
    | zero => decide
    | succ j => rw [fib_add]; omega

/-- `walk` moves the numbers at the places i and i + 1 on by `k` places. -/
theorem walk_spec (k : Nat) : ∀ i t,
    Calls program 0 [.int k, .int (fib i), .int (fib (i + 1))] ⟨[], t⟩ fun v s =>
      v = .int (fib (i + k)) ∧
        20 * s.steps ≤ 20 * t + k * (281 + 14 * i + 7 * k) + 20 * logs k + 100 := by
  induction k with
  | zero => intro i t; enter; simp
  | succ k ih =>
    intro i t
    have h1 : longest (k + 1 : Nat) 1 k ≤ (k + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h2 : logs (k + 1) = logs k + (k + 1).log2 := rfl
    have h3 : longest (fib i) (fib (i + 1)) (fib i + fib (i + 1) : Nat) ≤ (fib (i + 2)).log2 := by
      rw [← fib_add]
      exact longest_log (fib_mono (by omega)) (fib_mono (by omega)) (Nat.le_refl _)
    have h4 := fib_log (i + 2)
    have h5 : (k + 1) * (281 + 14 * i + 7 * (k + 1)) =
        k * (281 + 14 * (i + 1) + 7 * k) + (288 + 14 * i) := by
      simp only [Nat.succ_mul, Nat.mul_add]; omega
    enter
    rw [← fib_add i] at h3 ⊢
    exact (ih (i + 1) _).mono fun v s ⟨h6, h7⟩ =>
      ⟨by rw [h6, show i + 1 + k = i + (k + 1) by omega], by omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : program.Answers (args n) fun d k =>
    Correct n d ∧ 20 * k ≤ n * (281 + 7 * n) + 20 * logs n + 120 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  exact (walk_spec n 0 _).mono fun v s ⟨h1, h2⟩ =>
    ⟨.int _, h1, by rw [Nat.zero_add]; rfl, by omega⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 10000 := sizedBy_nat 10000

/-- The program's bound, as polynomials in n and its logarithm. -/
theorem bound (n : ℕ) : n * (281 + 7 * n) + 20 * logs n + 120 ≤
    Lists.logsAt [[140, 261, 7], [20, 20]] n (1 * n + 0).log2 := by
  have := logs_le n
  simp only [Lists.logsAt, Lists.polyAt, one_mul, add_zero, mul_zero, mul_one]; nlinarith

#eval ([11, 12, 13, 14, 15] : List Nat).map fun k =>
  (Lists.polyMean 10000 (Lists.logsP 1 0 k [[140, 261, 7], [20, 20]]) : Rat) / (2 ^ (k * 2) * 20)

/-- The program takes at most this many steps on average. -/
theorem certificate : Certified problem program 70300000 1 :=
  sizedBy.certify_logs 20 [[140, 261, 7], [20, 20]] 1 0 13
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

end Submission
