import BetterBound.ExecTactic
import BetterBound.Problems.TwinPrimes.Task

/-!
# The reference program for `twin-primes-between-squares`

It tests every number x between the two squares, one after another, and remembers
whether the two numbers before x were prime. A number between n · n and
(n + 1) · (n + 1) is prime if none of 2, 3, …, n divides it. To see whether d
divides x, the program counts up to x and starts again at 0 each time it reaches
d. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.TwinPrimes

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (twin-primes n)
  (define zero 0)
  (define one 1)
  (define x 0)
  (define i 0)
  (define j 0)
  (define d 0)
  (define m 0)
  (define count 0)
  (define prime 0)
  (define before 0)
  (define earlier 0)
  (define answer 0)
  ; x := x + n
  (define (add)
    (if (not (= j n))
        (begin
          (set! j (+ j 1))
          (set! x (+ x 1))
          (add))))
  ; x := n * n
  (define (square)
    (if (not (= i n))
        (begin
          (set! j 0)
          (add)
          (set! i (+ i 1))
          (square))))
  ; count from m to x, starting again at 0 at every multiple of d
  (define (divide)
    (if (not (= m x))
        (begin
          (set! m (+ m 1))
          (set! count (+ count 1))
          (if (= count d)
              (set! count 0))
          (divide))))
  ; prime := 0 if one of d + 1, ..., n divides x
  (define (try)
    (if (not (= d n))
        (begin
          (set! d (+ d 1))
          (set! m 0)
          (set! count 0)
          (divide)
          (if (= count zero)
              (set! prime 0))
          (try))))
  ; test the next i numbers after x
  (define (look)
    (if (not (= i zero))
        (begin
          (set! i (- i 1))
          (set! x (+ x 1))
          (set! prime 1)
          (set! d 1)
          (try)
          (if (= prime one)
              (if (= earlier one)
                  (set! answer 1)))
          (set! earlier before)
          (set! before prime)
          (look))))
  (square)
  (look)
  (set! i n)
  (look)
  answer)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-- `add` with `k` units left to add. -/
theorem add_spec {n : Nat} {i d m c p b e a : Val} {Q R} : ∀ k j x st, j + k = n →
    (∀ st', st' ≤ st + 4 * k + 1 →
      Q ⟨[N n, N 0, N 1, N (x + k), i, N n, d, m, c, p, b, e, a], [], st'⟩) →
    WP reference.stmt.add Q R ⟨[N n, N 0, N 1, N x, i, N j, d, m, c, p, b, e, a], [], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro j x st hj hQ
    obtain rfl : j = n := by omega
    wp_loop
    exact hQ _ (by omega)
  | succ k ih =>
    intro j x st hj hQ
    wp_loop
    exact ih _ _ _ (by omega) fun st' h => by wp_exact hQ st' (by omega)

/-- `square` with `k` rounds left. -/
theorem square_spec {n : Nat} {d m c p b e a : Val} {Q R} : ∀ k i j x st, i + k = n →
    (∀ j st', st' ≤ st + (4 * n + 5) * k + 1 →
      Q ⟨[N n, N 0, N 1, N (x + n * k), N n, j, d, m, c, p, b, e, a], [], st'⟩) →
    WP reference.stmt.square Q R ⟨[N n, N 0, N 1, N x, N i, j, d, m, c, p, b, e, a], [], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro i j x st hi hQ
    obtain rfl : i = n := by omega
    wp_loop
    exact hQ _ _ (by omega)
  | succ k ih =>
    intro i j x st hi hQ
    simp only [Nat.mul_succ] at hQ
    wp_loop
    refine add_spec n 0 _ _ (by omega) fun st' h => ?_
    wp
    refine ih _ _ _ _ (by omega) fun j st'' h' => ?_
    have e : x + n + n * k = x + (n * k + n) := by omega
    rw [e]
    exact hQ _ _ (by omega)

/-- `divide` leaves the remainder of x divided by d in `count`. -/
theorem divide_spec {x d : Nat} (hd : 0 < d) {n z o i j p b e a : Val} {Q R} : ∀ k m c st,
    m + k = x → c = m % d →
    (∀ st', st' ≤ st + 7 * k + 1 →
      Q ⟨[n, z, o, N x, i, j, N d, N x, N (x % d), p, b, e, a], [], st'⟩) →
    WP reference.stmt.divide Q R ⟨[n, z, o, N x, i, j, N d, N m, N c, p, b, e, a], [], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro m c st hm hc hQ
    obtain rfl : m = x := by omega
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

/-- None of d + 1, …, d + k divides x. -/
def Free (x d k : Nat) : Prop := ∀ t, d < t → t ≤ d + k → x % t ≠ 0

theorem free_succ {x d k : Nat} : Free x d (k + 1) ↔ x % (d + 1) ≠ 0 ∧ Free x (d + 1) k := by
  constructor
  · intro h
    exact ⟨h _ (by omega) (by omega), fun t h1 h2 => h t (by omega) (by omega)⟩
  · rintro ⟨h0, h⟩ t h1 h2
    by_cases e : t = d + 1
    · subst e; exact h0
    · exact h t (by omega) (by omega)

/-- `try` with `k` more numbers to try after `d`. -/
theorem try_spec {n x : Nat} {i j b e a : Val} {Q R} : ∀ k d m c p st, d + k = n →
    p ≤ 1 →
    (∀ m c p' st', p' ≤ 1 → (p' = 1 ↔ p = 1 ∧ Free x d k) → st' ≤ st + (7 * x + 10) * k + 1 →
      Q ⟨[N n, N 0, N 1, N x, i, j, N n, m, c, N p', b, e, a], [], st'⟩) →
    WP reference.stmt.try Q R ⟨[N n, N 0, N 1, N x, i, j, N d, m, c, N p, b, e, a], [], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro d m c p st hd hp hQ
    obtain rfl : d = n := by omega
    wp_loop
    exact hQ _ _ _ _ hp ⟨fun h => ⟨h, fun t h1 h2 => by omega⟩, fun h => h.1⟩ (by omega)
  | succ k ih =>
    intro d m c p st hd hp hQ
    simp only [free_succ, Nat.mul_succ] at hQ
    wp_loop
    refine divide_spec (by omega) x 0 _ _ (by omega) (Nat.zero_mod _).symm fun st' h' => ?_
    wp
    · refine ih _ _ _ _ _ (by omega) (by omega) fun m c p' st'' h1 h2 h3 => ?_
      exact hQ _ _ _ _ h1 (by rw [h2]; simp [h_2]) (by omega)
    · refine ih _ _ _ _ _ (by omega) hp fun m c p' st'' h1 h2 h3 => ?_
      exact hQ _ _ _ _ h1 (by rw [h2]; simp [h_2]) (by omega)

/-- Between the two squares, a number is prime if none of 2, …, n divides it. -/
theorem prime_iff {n x : Nat} (h1 : n * n < x) (h2 : x < (n + 1) * (n + 1)) :
    Prime x ↔ Free x 1 (n - 1) := by
  have hn : 1 ≤ n := by
    rcases n with _ | n
    · omega
    · omega
  have hx : n < x := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n hn) h1
  constructor
  · rintro ⟨-, h⟩ t ht1 ht2 h0
    rcases h t (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  · intro h
    refine ⟨by omega, fun d hd => ?_⟩
    obtain ⟨e, he⟩ := hd
    by_cases d1 : d = 1
    · exact Or.inl d1
    right
    by_cases e1 : e = 1
    · rw [he, e1, Nat.mul_one]
    exfalso
    have d0 : d ≠ 0 := by rintro rfl; omega
    have e0 : e ≠ 0 := by rintro rfl; omega
    by_cases dn : d ≤ n
    · exact h d (by omega) (by omega) (by rw [he]; exact Nat.mul_mod_right d e)
    by_cases en : e ≤ n
    · exact h e (by omega) (by omega) (by rw [he]; exact Nat.mul_mod_left d e)
    have := Nat.mul_le_mul (show n + 1 ≤ d by omega) (show n + 1 ≤ e by omega)
    omega

/-- Twin primes after `s`, the larger of them at most `x`. -/
def Seen (s x : Nat) : Prop := ∃ p, s < p ∧ p + 2 ≤ x ∧ Prime p ∧ Prime (p + 2)

theorem seen_succ {s x : Nat} :
    Seen s (x + 1) ↔ Seen s x ∨ (s < x - 1 ∧ Prime (x - 1) ∧ Prime (x + 1)) := by
  constructor
  · rintro ⟨p, h1, h2, h3, h4⟩
    by_cases h : p + 2 ≤ x
    · exact Or.inl ⟨p, h1, h, h3, h4⟩
    · obtain rfl : x = p + 1 := by omega
      exact Or.inr ⟨h1, h3, h4⟩
  · rintro (⟨p, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨p, h1, by omega, h3, h4⟩
    · refine ⟨x - 1, h1, by omega, h2, ?_⟩
      rwa [show x - 1 + 2 = x + 1 by omega]

/-- `look` with `k` numbers left to test after `x`. The flags say whether x and
x - 1 are primes after the first square, and whether twin primes were seen. -/
theorem look_spec {n K : Nat} (hK : (7 * (n * n + 2 * n) + 10) * (n - 1) + 14 ≤ K) {j : Val} {Q R} :
    ∀ k x d m c p b e a st, n * n ≤ x → x + k ≤ n * n + 2 * n → b ≤ 1 → e ≤ 1 → a ≤ 1 →
    (b = 1 ↔ n * n < x ∧ Prime x) → (e = 1 ↔ n * n < x - 1 ∧ Prime (x - 1)) →
    (a = 1 ↔ Seen (n * n) x) →
    (∀ d m c p b e a st', b ≤ 1 → e ≤ 1 → a ≤ 1 →
      (b = 1 ↔ n * n < x + k ∧ Prime (x + k)) →
      (e = 1 ↔ n * n < x + k - 1 ∧ Prime (x + k - 1)) →
      (a = 1 ↔ Seen (n * n) (x + k)) → st' ≤ st + K * k + 1 →
      Q ⟨[N n, N 0, N 1, N (x + k), N 0, j, d, m, c, p, N b, N e, N a], [], st'⟩) →
    WP reference.stmt.look Q R
      ⟨[N n, N 0, N 1, N x, N k, j, d, m, c, p, N b, N e, N a], [], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro x d m c p b e a st hx hk hb he ha qb qe qa hQ
    wp_loop
    exact hQ _ _ _ _ _ _ _ _ hb he ha qb qe qa (by omega)
  | succ k ih =>
    intro x d m c p b e a st hx hk hb he ha qb qe qa hQ
    simp only [Nat.mul_succ] at hQ
    have hn : 1 ≤ n := by
      rcases n with _ | n
      · omega
      · omega
    have sq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    have hc : (7 * (x + 1) + 10) * (n - 1) ≤ (7 * (n * n + 2 * n) + 10) * (n - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have pr := prime_iff (n := n) (x := x + 1) (by omega) (by omega)
    wp_loop
    refine try_spec (n - 1) 1 _ _ _ _ (by omega) (by omega) fun m c p' st' h1 h2 h3 => ?_
    simp only [true_and] at h2
    rw [← pr] at h2
    have next := seen_succ (s := n * n) (x := x)
    have go : ∀ a' st'', a' ≤ 1 → (a' = 1 ↔ a = 1 ∨ (p' = 1 ∧ e = 1)) → st'' ≤ st + K →
        WP reference.stmt.look Q R
          ⟨[N n, N 0, N 1, N (x + 1), N k, j, N n, m, c, N p', N p', N b, N a'], [], st''⟩ := by
      intro a' st'' g1 g2 g3
      refine ih _ _ _ _ _ _ _ _ _ (by omega) (by omega) h1 hb g1 ?_ ?_ ?_ ?_
      · rw [h2]; exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · simpa using qb
      · rw [g2, next, qa, h2, qe]
        constructor
        · rintro (h | ⟨h, h', h''⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h', h'', h⟩
        · rintro (h | ⟨h, h', h''⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h'', h, h'⟩
      · intro d m c p b e a st3 f1 f2 f3 f4 f5 f6 f7
        have e1 : x + 1 + k = x + (k + 1) := by omega
        rw [e1] at f4 f5 f6 ⊢
        exact hQ _ _ _ _ _ _ _ _ f1 f2 f3 f4 f5 f6 (by omega)
    wp <;> refine go _ _ (by omega) (by omega) (by omega)

/-- The reference program answers every number n in at most
`((7 (n² + 2 n) + 10) n + 14) · 2 n + (4 n + 5) n + 20` steps. -/
theorem reference_spec (n : Nat) :
    ∃ f, (run reference.code f (init n)).status = .halted ∧
      (run reference.code f (init n)).steps ≤
        ((7 * (n * n + 2 * n) + 10) * (n - 1) + 14) * (2 * n) + (4 * n + 5) * n + 20 ∧
      Correct n (run reference.code f (init n)) := by
  wp_program reference
  refine square_spec n 0 _ _ _ (by omega) fun j st h => ?_
  simp only [Nat.zero_add]
  wp
  have none : ¬ Seen (n * n) (n * n) := by rintro ⟨p, h1, h2, -⟩; omega
  refine look_spec (Nat.le_refl _) n _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by simp) (by simp; omega) (by simp [none]) ?_
  intro d m c p b e a st1 h1 h2 h3 h4 h5 h6 h7
  wp
  refine look_spec (Nat.le_refl _) n _ _ _ _ _ _ _ _ _ (by omega) (by omega) h1 h2 h3 h4 h5 h6 ?_
  intro d m c p b e a st2 g1 g2 g3 g4 g5 g6 g7
  wp
  refine ⟨?_, fun t ht _ => flag_answers g3 (g6.trans ?_) (ht 0 _ rfl)⟩
  · simp only
    have := Nat.mul_add ((7 * (n * n + 2 * n) + 10) * (n - 1) + 14) n n
    rw [show n + n = 2 * n by omega] at this
    omega
  · have sq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    unfold Seen Twins
    constructor <;> rintro ⟨p, p1, p2, p3⟩ <;> exact ⟨p, p1, by omega, p3⟩

end BetterBound.Problems.TwinPrimes
