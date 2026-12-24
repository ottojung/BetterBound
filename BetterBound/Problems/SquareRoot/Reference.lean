import BetterBound.ExecTactic
import BetterBound.Problems.SquareRoot.Task

/-!
# The reference program for `square-root`

The squares 0, 1, 4, 9, 16, … are 1, 3, 5, 7, … apart. So the program takes 1,
then 3, then 5 and so on away from n, one unit at a time, and counts how often
that works. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.SquareRoot

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (square-root n)
  (define zero 0)
  (define root 0)
  (define odd 1)
  (define k 0)
  ; take k away from n, one at a time, and stop when either is used up
  (define (take)
    (if (not (= k zero))
        (if (not (= n zero))
            (begin
              (set! n (- n 1))
              (set! k (- k 1))
              (take)))))
  (define (climb)
    (set! k odd)
    (take)
    (if (= k zero)
        (begin
          (set! root (+ root 1))
          (set! odd (+ odd 2))
          (climb))))
  (climb)
  root)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

theorem take_spec {a b : Val} {Q R} : ∀ k n st,
    (∀ st', st' ≤ st + 5 * min n k + 1 + 2 * min 1 (k - n) → Q ⟨[N (n - k), N 0, a, b, N (k - n)], [], st'⟩) →
    WP reference.stmt.take Q R ⟨[N n, N 0, a, b, N k], [], st⟩ := by
  intro k
  induction k with
  | zero => intro n st hQ; wp_loop; wp_exact hQ (st + 1) (by omega)
  | succ k ih =>
    intro n st hQ
    match n with
    | 0 => wp_loop; wp_exact hQ (st + 3) (by omega)
    | n + 1 => wp_loop; exact ih _ _ fun st' h => by wp_exact hQ st' (by omega)

theorem climb_spec {n : Nat} {Q R} : ∀ m r k st, m + r * r = n →
    (∀ r a b k st', r * r ≤ n → n < (r + 1) * (r + 1) → st' ≤ st + 14 * m + 6 →
      Q ⟨[a, N 0, N r, b, k], [], st'⟩) →
    WP reference.stmt.climb Q R ⟨[N m, N 0, N r, N (2 * r + 1), k], [], st⟩ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro r k st hm hQ
    have e : (r + 1) * (r + 1) = r * r + (2 * r + 1) := by simp only [Nat.succ_mul, Nat.mul_succ]; omega
    wp_loop
    refine take_spec _ _ _ fun st' h => ?_
    wp
    · refine ih (m - (2 * r + 1)) (by omega) (r + 1) _ _ (by omega) ?_
      intro r a b k st'' h1 h2 h3
      exact hQ _ _ _ _ _ h1 h2 (by omega)
    · exact hQ _ _ _ _ _ (by omega) (by omega) (by omega)

/-- The reference program answers every number n in at most `14 n + 12` steps. -/
theorem reference_spec (n : Nat) :
    ∃ f, (run reference.code f (init n)).status = .halted ∧
      (run reference.code f (init n)).steps ≤ 14 * n + 12 ∧
      Correct n (run reference.code f (init n)) := by
  wp_program reference
  refine climb_spec (n := n) n 0 _ _ (by omega) fun r a b k st h1 h2 h => ?_
  wp
  exact ⟨by simp only; omega, fun t ht _ => ⟨r, h1, h2, ht 0 _ rfl⟩⟩

end BetterBound.Problems.SquareRoot
