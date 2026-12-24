import BetterBound.ExecTactic
import BetterBound.Problems.FewestCoins.Task

/-!
# The reference program for `fewest-coins`

It pays with the largest coin as often as it can, then with the next one, and so
on. For these four coins that is always best. It takes a coin's value away one
cent at a time. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.FewestCoins

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (fewest-coins cents)
  (define zero 0)
  (define coins 0)
  (define left 0)
  (define k 0)
  ; take k away from left, one at a time, and stop when either is used up
  (define (take)
    (if (not (= k zero))
        (if (not (= left zero))
            (begin
              (set! left (- left 1))
              (set! k (- k 1))
              (take)))))
  ; pay with this coin for as long as there is enough left
  (define (pay coin)
    (set! left cents)
    (set! k coin)
    (take)
    (if (= k zero)
        (begin
          (set! cents left)
          (set! coins (+ coins 1))
          (pay coin))))
  (pay 25)
  (pay 10)
  (pay 5)
  (pay 1)
  coins)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

theorem take_spec {a b c : Val} {Q R} : ∀ k n st,
    (∀ st', st' ≤ st + 5 * min n k + 1 + 2 * min 1 (k - n) → Q ⟨[a, N 0, b, N (n - k), N (k - n), c], [], st'⟩) →
    WP reference.stmt.take Q R ⟨[a, N 0, b, N n, N k, c], [], st⟩ := by
  intro k
  induction k with
  | zero => intro n st hQ; wp_loop; wp_exact hQ (st + 1) (by omega)
  | succ k ih =>
    intro n st hQ
    match n with
    | 0 => wp_loop; wp_exact hQ (st + 3) (by omega)
    | n + 1 => wp_loop; exact ih _ _ fun st' h => by wp_exact hQ st' (by omega)

/-- `pay` with a coin of `c` cents pays `q` coins and leaves `r` cents. -/
theorem pay_spec {c r : Nat} (hr : r < c) {Q R} : ∀ q n m l k st, n = q * c + r →
    (∀ l k st', st' ≤ st + q * (5 * c + 8) + 5 * c + 6 → Q ⟨[N r, N 0, N (m + q), l, k, N c], [], st'⟩) →
    WP reference.stmt.pay Q R ⟨[N n, N 0, N m, l, k, N c], [], st⟩ := by
  intro q
  induction q with
  | zero =>
    intro n m l k st hn hQ
    obtain rfl : n = r := by omega
    wp_loop
    refine take_spec _ _ _ fun st' h => ?_
    wp
    exact hQ _ _ _ (by omega)
  | succ q ih =>
    intro n m l k st hn hQ
    rw [Nat.succ_mul] at hn
    wp_loop
    refine take_spec _ _ _ fun st' h => ?_
    wp
    refine ih _ _ _ _ _ (by omega) fun l k st'' h' => ?_
    rw [Nat.succ_mul] at hQ
    wp_exact hQ l k st'' (by omega)

/-- The number of coins the program pays. -/
def greedy (n : Nat) : Nat := n / 25 + n % 25 / 10 + n % 25 % 10 / 5 + n % 25 % 10 % 5

theorem greedy_pays (n : Nat) : Pays (greedy n) n :=
  ⟨n % 25 % 10 % 5, n % 25 % 10 / 5, n % 25 / 10, n / 25, by omega, by unfold greedy; omega⟩

/-- One more coin of any kind raises the number the program pays by at most 1. -/
theorem greedy_add (n : Nat) : greedy (n + 1) ≤ greedy n + 1 ∧ greedy (n + 5) ≤ greedy n + 1 ∧
    greedy (n + 10) ≤ greedy n + 1 ∧ greedy (n + 25) ≤ greedy n + 1 := by
  unfold greedy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem greedy_least (n k : Nat) (h : Pays k n) : greedy n ≤ k := by
  obtain ⟨a, b, c, d, rfl, rfl⟩ := h
  have hd : greedy (25 * d) ≤ d := by unfold greedy; omega
  have hc : greedy (25 * d + 10 * c) ≤ d + c := by
    induction c with
    | zero => exact hd
    | succ c ih => have := (greedy_add (25 * d + 10 * c)).2.2.1; exact Nat.le_trans this (by omega)
  have hb : greedy (25 * d + 10 * c + 5 * b) ≤ d + c + b := by
    induction b with
    | zero => exact hc
    | succ b ih =>
      have := (greedy_add (25 * d + 10 * c + 5 * b)).2.1; exact Nat.le_trans this (by omega)
  have ha : greedy (25 * d + 10 * c + 5 * b + a) ≤ d + c + b + a := by
    induction a with
    | zero => exact hb
    | succ a ih =>
      have := (greedy_add (25 * d + 10 * c + 5 * b + a)).1; exact Nat.le_trans this (by omega)
  rw [show a + 5 * b + 10 * c + 25 * d = 25 * d + 10 * c + 5 * b + a by omega]
  omega

/-- The reference program answers every amount of n cents in at most
`133 n / 25 + 480` steps. -/
theorem reference_spec (n : Nat) :
    ∃ f, (run reference.code f (init n)).status = .halted ∧
      25 * (run reference.code f (init n)).steps ≤ 133 * n + 12000 ∧
      Correct n (run reference.code f (init n)) := by
  have key : ∃ f, (run reference.code f (init n)).status = .halted ∧
      (run reference.code f (init n)).steps ≤ 133 * (n / 25) + 480 ∧
      Correct n (run reference.code f (init n)) := by
    wp_program reference
    refine pay_spec (Nat.mod_lt n (by omega : 0 < 25)) (n / 25) n _ _ _ _ (by omega) ?_
    intro l k st1 h1
    wp
    refine pay_spec (Nat.mod_lt (n % 25) (by omega : 0 < 10)) (n % 25 / 10) (n % 25) _ _ _ _ (by omega) ?_
    intro l k st2 h2
    wp
    refine pay_spec (Nat.mod_lt (n % 25 % 10) (by omega : 0 < 5)) (n % 25 % 10 / 5) (n % 25 % 10) _ _ _ _ (by omega) ?_
    intro l k st3 h3
    wp
    refine pay_spec (r := 0) (by omega : 0 < 1) (n % 25 % 10 % 5) (n % 25 % 10 % 5) _ _ _ _ (by omega) ?_
    intro l k st4 h4
    wp
    refine ⟨by simp only; omega, fun t h _ => ⟨greedy n, greedy_pays n, greedy_least n, ?_⟩⟩
    rw [h 0 _ rfl, greedy, Nat.zero_add]
  obtain ⟨f, h1, h2, h3⟩ := key
  exact ⟨f, h1, by omega, h3⟩

end BetterBound.Problems.FewestCoins
