import BetterBound.Reader
import BetterBound.Problems.Counting
import BetterBound.Problems.FibonacciLastDigit.Task

/-!
# The reference program for `fibonacci-last-digit`

It keeps the last digits of two neighbouring Fibonacci numbers and moves both one place on,
n times. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.FibonacciLastDigit

/-- The reference program. -/
def reference : Program := scheme! "
; the last digit of the sum of two digits
(define (add-digits a b)
  (let* ((sum (+ a b)))
    (if (< sum 10)
        sum
        (- sum 10))))

; move the last digits of two neighbours one place on, left times
(define (walk left this next)
  (if (= left 0)
      this
      (walk (- left 1) next (add-digits this next))))

(define (fibonacci-last-digit n)
  (walk n 0 1))"

theorem add_spec {a b : Nat} (ha : a < 10) (hb : b < 10) (t : Nat) :
    Calls reference 0 [.int a, .int b] ⟨[], t⟩ fun v s =>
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
    Calls reference 1 [.int k, .int (fib i % 10 : Nat), .int (fib (i + 1) % 10 : Nat)] ⟨[], t⟩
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
theorem spec (n : Nat) : reference.Answers (args n) fun d k =>
    Correct n d ∧ k ≤ 31 * n + logs n + 6 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  exact (walk_spec n 0 _).mono fun v s ⟨h1, h2⟩ =>
    ⟨.int _, h1, by rw [Nat.zero_add]; rfl, by omega⟩

end BetterBound.Problems.FibonacciLastDigit
