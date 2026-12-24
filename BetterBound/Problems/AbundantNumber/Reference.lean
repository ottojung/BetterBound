import BetterBound.ExecTactic
import BetterBound.Problems.AbundantNumber.Task

/-!
# The reference program for `abundant-number`

It tries every smaller number d. It counts up to n and starts again at 0 each
time it reaches d, so d divides n if the count is at 0 at the end. Then it adds d
to the sum, one unit at a time, and answers 1 if that takes the sum past n. This
file uses only Lean's core library.
-/

namespace BetterBound.Problems.AbundantNumber

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (abundant-number n)
  (define zero 0)
  (define d 0)
  (define m 0)
  (define count 0)
  (define sum 0)
  (define answer 0)
  ; count from m to n, starting again at 0 at every multiple of d
  (define (divide)
    (if (not (= m n))
        (begin
          (set! m (+ m 1))
          (set! count (+ count 1))
          (if (= count d)
              (set! count 0))
          (divide))))
  ; sum := sum + d, and answer := 1 if the sum goes past n
  (define (add)
    (if (not (= count d))
        (begin
          (if (= sum n)
              (set! answer 1))
          (set! count (+ count 1))
          (set! sum (+ sum 1))
          (add))))
  (define (try)
    (set! d (+ d 1))
    (if (not (= d n))
        (begin
          (set! m 0)
          (set! count 0)
          (divide)
          (if (= count zero)
              (add))
          (try))))
  (if (not (= n zero))
      (try))
  answer)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-- `divide` leaves the remainder of n divided by d in `count`. -/
theorem divide_spec {n d : Nat} (hd : 0 < d) {z s a : Val} {Q R} : ∀ k m c st, m + k = n →
    c = m % d →
    (∀ st', st' ≤ st + 7 * k + 1 → Q ⟨[N n, z, N d, N n, N (n % d), s, a], [], st'⟩) →
    WP reference.stmt.divide Q R ⟨[N n, z, N d, N m, N c, s, a], [], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro m c st hm hc hQ
    obtain rfl : m = n := by omega
    subst hc
    wp_loop
    exact hQ _ (by omega)
  | succ k ih =>
    intro m c st hm hc hQ
    have hlt : c < d := hc ▸ Nat.mod_lt m hd
    have hs : (m + 1) % d = if c + 1 = d then 0 else c + 1 := by
      rw [Nat.add_mod, ← hc]
      split
      · next h =>
        rcases Nat.lt_or_ge 1 d with h1 | h1
        · rw [Nat.mod_eq_of_lt h1, h, Nat.mod_self]
        · obtain rfl : d = 1 := by omega
          omega
      · rw [Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt (by omega)]
    wp_loop <;> refine ih _ _ _ (by omega) (by rw [hs]; split <;> omega) ?_ <;>
      exact fun st' h => hQ _ (by omega)

/-- `add` with `k` units left to add. -/
theorem add_spec {n : Nat} {z m : Val} {d : Nat} {Q R} : ∀ k c s a st, c + k = d →
    a ≤ 1 → (a = 1 ↔ n < s) →
    (∀ a' st', a' ≤ 1 → (a' = 1 ↔ n < s + k) → st' ≤ st + 6 * k + 1 →
      Q ⟨[N n, z, N d, m, N d, N (s + k), N a'], [], st'⟩) →
    WP reference.stmt.add Q R ⟨[N n, z, N d, m, N c, N s, N a], [], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro c s a st hc ha h hQ
    obtain rfl : c = d := by omega
    wp_loop
    exact hQ _ _ ha h (by omega)
  | succ k ih =>
    intro c s a st hc ha h hQ
    wp_loop <;> exact ih _ _ _ _ (by omega) (by omega) (by omega) fun a' st' h1 h2 h3 => by
      wp_exact hQ a' st' h1 (by omega) (by omega)

/-- The sum of the numbers from 1 up to, but not including, `d` that divide `n`. -/
def below (n d : Nat) : Nat := ((List.range d).filter fun e => 1 ≤ e ∧ e ∣ n).sum

theorem below_succ {n d : Nat} (hd : 1 ≤ d) :
    below n (d + 1) = below n d + if n % d = 0 then d else 0 := by
  unfold below
  rw [List.range_succ, List.filter_append, List.sum_append]
  congr 1
  by_cases h : d ∣ n
  · simp [h, hd, Nat.mod_eq_zero_of_dvd h]
  · have : n % d ≠ 0 := fun h' => h (Nat.dvd_of_mod_eq_zero h')
    simp [h, this]

/-- `try` with `k` more numbers to try after `d`. -/
theorem try_spec {n : Nat} {Q R} : ∀ k d s a m c st, d + k + 1 = n →
    s = below n (d + 1) → a ≤ 1 → (a = 1 ↔ n < s) →
    (∀ a m c st', a ≤ 1 → (a = 1 ↔ n < divisorSum n) → st' ≤ st + (10 * n + 12) * k + 2 →
      Q ⟨[N n, N 0, N n, m, c, N (divisorSum n), N a], [], st'⟩) →
    WP reference.stmt.try Q R ⟨[N n, N 0, N d, m, c, N s, N a], [], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro d s a m c st hd hs ha h hQ
    subst hs
    obtain rfl : d + 1 = n := by omega
    wp_loop
    exact hQ _ _ _ _ ha h (by omega)
  | succ k ih =>
    intro d s a m c st hd hs ha h hQ
    have e := below_succ (n := n) (d := d + 1) (by omega)
    rw [← hs] at e
    simp only [Nat.mul_succ] at hQ
    wp_loop
    refine divide_spec (by omega) n 0 _ _ (by omega) (Nat.zero_mod _).symm fun st' h' => ?_
    wp
    · rw [h_2]
      -- a smaller number that divides n is at most half of n
      have half : 2 * (d + 1) ≤ n := by
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h_2
        rcases q with _ | _ | q
        · omega
        · omega
        · rw [hq, Nat.mul_comm 2]
          exact Nat.mul_le_mul_left _ (by omega)
      refine add_spec (d + 1) 0 _ _ _ (by omega) ha h fun a' st'' h1 h2 h3 => ?_
      wp
      rw [ite_eq_left h_2] at e
      exact ih _ _ _ _ _ _ (by omega) e.symm h1 h2 fun a m c st3 g1 g2 g3 =>
        hQ _ _ _ _ g1 g2 (by omega)
    · rw [ite_eq_right h_2] at e
      exact ih _ _ _ _ _ _ (by omega) e.symm ha h fun a m c st3 g1 g2 g3 =>
        hQ _ _ _ _ g1 g2 (by omega)

/-- The reference program answers every number n in at most `10 n² + 12 n + 15`
steps. -/
theorem reference_spec (n : Nat) :
    ∃ f, (run reference.code f (init n)).status = .halted ∧
      (run reference.code f (init n)).steps ≤ (10 * n + 12) * n + 15 ∧
      Correct n (run reference.code f (init n)) := by
  wp_program reference
  · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e : (10 * n + 12) * n = (10 * n + 12) * k + (10 * n + 12) := by
      have := Nat.mul_succ (10 * n + 12) k
      rwa [Nat.succ_eq_add_one, ← hk] at this
    refine try_spec k 0 _ _ _ _ _ (by omega) (by simp [below]) (by omega) (by omega)
      fun a m c st h1 h2 h => ?_
    wp
    exact ⟨by simp only; omega, fun t ht _ => flag_answers h1 h2 (ht 0 _ rfl)⟩
  · obtain rfl : n = 0 := by omega
    exact ⟨by simp only; omega, fun t ht _ => answers_of_false (by unfold Abundant; decide)
      (ht 0 _ rfl)⟩

end BetterBound.Problems.AbundantNumber
