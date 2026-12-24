import BetterBound.ExecTactic
import BetterBound.Problems.FibonacciLastDigit.Task

/-!
# The reference program for `fibonacci-last-digit`

It keeps the last digits of two neighbouring Fibonacci numbers and moves both one
place on, n times. It adds two digits by counting, and starts again at 0 when the
count reaches ten. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.FibonacciLastDigit

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (fibonacci-last-digit n)
  (define zero 0)
  (define ten 10)
  (define this 0)
  (define next 1)
  (define sum 0)
  (define left 0)
  ; add left to sum, one at a time, and keep only the last digit
  (define (add)
    (if (not (= left zero))
        (begin
          (set! sum (+ sum 1))
          (if (= sum ten)
              (set! sum 0))
          (set! left (- left 1))
          (add))))
  ; move both digits one place on, n times
  (define (walk)
    (if (not (= n zero))
        (begin
          (set! sum this)
          (set! left next)
          (add)
          (set! this next)
          (set! next sum)
          (set! n (- n 1))
          (walk))))
  (walk)
  this)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-- `add` adds `k` to the digit `s`. -/
theorem add_spec {n a b : Val} {Q R} : ∀ k s st, s < 10 →
    (∀ st', st' ≤ st + 7 * k + 1 → Q ⟨[n, N 0, N 10, a, b, N ((s + k) % 10), N 0], [], st'⟩) →
    WP reference.stmt.add Q R ⟨[n, N 0, N 10, a, b, N s, N k], [], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro s st hs hQ
    wp_loop
    wp_exact hQ _ (Nat.le_refl _)
  | succ k ih =>
    intro s st hs hQ
    wp_loop <;> refine ih _ _ (by omega) ?_ <;> intro st' h
    · rw [show (0 + k) % 10 = (s + (k + 1)) % 10 by omega]; exact hQ _ (by omega)
    · rw [show (s + 1 + k) % 10 = (s + (k + 1)) % 10 by omega]; exact hQ _ (by omega)

/-- `walk` moves the digits of the numbers i and i + 1 on by `k` places. -/
theorem walk_spec {Q R} : ∀ k i s l st,
    (∀ b s l st', st' ≤ st + 72 * k + 1 → Q ⟨[N 0, N 0, N 10, N (fib (i + k) % 10), b, s, l], [], st'⟩) →
    WP reference.stmt.walk Q R
      ⟨[N k, N 0, N 10, N (fib i % 10), N (fib (i + 1) % 10), s, l], [], st⟩ := by
  intro k
  induction k with
  | zero => intro i s l st hQ; wp_loop; exact hQ _ _ _ _ (by omega)
  | succ k ih =>
    intro i s l st hQ
    wp_loop
    refine add_spec _ _ _ (by omega) ?_
    intro st' h
    wp
    rw [show (fib i % 10 + fib (i + 1) % 10) % 10 = fib (i + 1 + 1) % 10 by
      rw [show fib (i + 1 + 1) = fib i + fib (i + 1) from rfl]; omega]
    refine ih _ _ _ _ ?_
    intro b s l st'' h'
    rw [show i + 1 + k = i + (k + 1) by omega]
    exact hQ _ _ _ _ (by omega)

/-- The reference program answers every number n in at most `72 n + 9` steps. -/
theorem reference_spec (n : Nat) :
    ∃ f, (run reference.code f (init n)).status = .halted ∧
      (run reference.code f (init n)).steps ≤ 72 * n + 9 ∧
      Correct n (run reference.code f (init n)) := by
  wp_program reference
  refine walk_spec n 0 _ _ _ ?_
  intro b s l st h
  wp
  exact ⟨by simp only; omega, fun t h _ => by simpa [Correct, N] using h 0 _ rfl⟩

end BetterBound.Problems.FibonacciLastDigit
