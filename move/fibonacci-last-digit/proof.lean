import BetterBound.Problems.FibonacciLastDigit
import BetterBound.Certify
import BetterBound.Library.Counting

/-! # The starting program for `fibonacci-last-digit`

It keeps the last digits of two neighbouring Fibonacci numbers and moves both one place on,
n times.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.FibonacciLastDigit

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem add_spec {a b : Nat} (ha : a < 10) (hb : b < 10) (t : Nat) :
    Calls program 0 [.int a, .int b] ⟨[], t⟩ fun v s =>
      v = .int ((a + b) % 10 : Nat) ∧ s.heap = [] ∧ s.steps ≤ t + 20 := by
  have h1 : longest a b (a + b : Nat) ≤ 4 := longest_le (by omega) (by omega) (by omega)
  have h2 : shorter (a + b : Nat) 10 ≤ 3 := shorter_le (by omega)
  enter
  split
  · next h => exact ⟨by rw [Val.int.injEq]; omega, by omega⟩
  · next h =>
    have h3 : longest (a + b : Nat) 10 ((a + b : Nat) - 10) ≤ 4 :=
      longest_le (by omega) (by omega) (by omega)
    exact ⟨by rw [Val.int.injEq]; omega, by omega⟩

/-- `walk` moves the last digits of the numbers i and i + 1 on by `k` places. -/
theorem walk_spec (k : Nat) : ∀ i t,
    Calls program 1 [.int k, .int (fib i % 10 : Nat), .int (fib (i + 1) % 10 : Nat)] ⟨[], t⟩
      fun v s => v = .int (fib (i + k) % 10 : Nat) ∧ s.steps ≤ t + 31 * k + logs k + 5 := by
  induction k with
  | zero => intro i t; enter; simp
  | succ k ih =>
    intro i t
    have h1 : longest (k + 1 : Nat) 1 k ≤ (k + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h2 : logs (k + 1) = logs k + (k + 1).log2 := rfl
    enter
    refine (add_spec (by omega) (by omega) _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, hs⟩
    step
    rw [show (fib i % 10 + fib (i + 1) % 10) % 10 = fib (i + 1 + 1) % 10 by
      rw [show fib (i + 1 + 1) = fib i + fib (i + 1) from rfl]; omega]
    exact (ih (i + 1) _).mono fun v s ⟨h3, h4⟩ =>
      ⟨by rw [h3, show i + 1 + k = i + (k + 1) by omega], by simp only at hs; omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : program.Answers (args n) fun d k =>
    Correct n d ∧ k ≤ 31 * n + logs n + 6 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  exact (walk_spec n 0 _).mono fun v s ⟨h1, h2⟩ =>
    ⟨.int _, h1, by rw [Nat.zero_add]; rfl, by omega⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- The program's bound, as polynomials in n and its logarithm. -/
theorem bound (n : ℕ) : 31 * n + logs n + 6 ≤
    Lists.polyAt [7, 30] n + Lists.polyAt [1, 1] n * (1 * n + 0).log2 := by
  have := logs_le n
  simp only [Lists.polyAt, one_mul, add_zero, mul_zero, mul_one]; linarith

/-- The program takes at most 40,972 steps on average. -/
theorem certificate : Certified problem program 40972 1 :=
  sizedBy.certify [7, 30] [1, 1] 1 0 10
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

end Submission
