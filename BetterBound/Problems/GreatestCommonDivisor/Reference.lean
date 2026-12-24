import BetterBound.ExecTactic
import BetterBound.Problems.Rows
import BetterBound.Problems.GreatestCommonDivisor.Task

/-!
# The reference program for `greatest-common-divisor`

Euclid's method from about 300 BC, in its first form: take the smaller number
away from the larger one, again and again, until one of them is 0. The other one
is the answer. The program takes numbers away one unit at a time. This file uses
only Lean's core library.
-/

namespace BetterBound.Problems.GreatestCommonDivisor

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (greatest-common-divisor row)
  (define zero 0)
  (define sixteen 16)
  (define pos 0)
  (define k 0)
  (define bit 0)
  (define digits 0)
  (define a 0)
  (define b 0)
  (define x 0)
  (define y 0)
  ; copy the 16 digits from pos on
  (define (fetch)
    (if (not (= k sixteen))
        (begin
          (set! bit (vector-ref row pos))
          (vector-set! digits k bit)
          (set! k (+ k 1))
          (set! pos (+ pos 1))
          (fetch))))
  ; take 1 from x and from y until one of them is 0
  (define (take)
    (if (not (= x zero))
        (if (not (= y zero))
            (begin
              (set! x (- x 1))
              (set! y (- y 1))
              (take)))))
  ; take the smaller number away from the larger one until one of them is 0
  (define (reduce)
    (if (not (= a zero))
        (if (not (= b zero))
            (begin
              (set! x a)
              (set! y b)
              (take)
              (if (= x zero)
                  (set! b y)
                  (set! a x))
              (reduce)))))
  (set! digits (make-vector sixteen 0))
  (fetch)
  (set! a (vector->number digits))
  (set! k 0)
  (fetch)
  (set! b (vector->number digits))
  (reduce)
  (if (= a zero)
      (set! a b))
  a)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-- `fetch` with `m` more digits to copy. -/
theorem fetch_spec {x : List Bool} {p n : Nat} (hx : At x p 16 n) {a b u v : Val} {Q R} :
    ∀ m k t s st, k + m = 16 → Loaded 16 n k s →
    (∀ t s st', Loaded 16 n 16 s → st' ≤ st + 7 * m + 1 →
      Q ⟨[.vec 0, N 0, N 16, N (p + 16), N 16, t, .vec 1, a, b, u, v], [x, s], st'⟩) →
    WP reference.stmt.fetch Q R
      ⟨[.vec 0, N 0, N 16, N (p + k), N k, t, .vec 1, a, b, u, v], [x, s], st⟩ := by
  have hin := hx.inside
  intro m
  induction m with
  | zero =>
    intro k t s st hk hs hQ
    obtain rfl : k = 16 := by omega
    wp_loop
    exact hQ _ _ _ hs (by omega)
  | succ m ih =>
    intro k t s st hk hs hQ
    have hl := hs.len
    wp_loop
    exact ih (k + 1) _ _ _ (by omega) (hs.next hx (by omega)) fun t s st' h1 h2 =>
      hQ _ _ _ h1 (by omega)

theorem take_spec {r p k t d a b : Val} {h₁ h₂ : List Bool} {Q R} : ∀ x y st,
    (∀ st', st' ≤ st + 5 * min x y + 3 →
      Q ⟨[r, N 0, N 16, p, k, t, d, a, b, N (x - y), N (y - x)], [h₁, h₂], st'⟩) →
    WP reference.stmt.take Q R ⟨[r, N 0, N 16, p, k, t, d, a, b, N x, N y], [h₁, h₂], st⟩ := by
  intro x
  induction x with
  | zero => intro y st hQ; wp_loop; wp_exact hQ (st + 1) (by omega)
  | succ x ih =>
    intro y st hQ
    match y with
    | 0 => wp_loop; wp_exact hQ (st + 3) (by omega)
    | y + 1 => wp_loop; exact ih _ _ fun st' h => by wp_exact hQ st' (by omega)

/-- Taking `b` away from `a` changes nothing about which numbers divide both. -/
theorem dvd_sub_iff {a b : Nat} (h : b ≤ a) (d : Nat) : d ∣ a - b ∧ d ∣ b ↔ d ∣ a ∧ d ∣ b := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have := Nat.dvd_add h1 h2; rwa [Nat.sub_add_cancel h] at this, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Nat.dvd_sub h1 h2, h2⟩

/-- `reduce` ends with one of the numbers 0, and the same numbers divide both at
the end as at the start. -/
theorem reduce_spec {r p k t d : Val} {h₁ h₂ : List Bool} {Q R} : ∀ m a b x y st, a + b ≤ m →
    (∀ a' b' x y st', (a' = 0 ∨ b' = 0) → (∀ d, d ∣ a' ∧ d ∣ b' ↔ d ∣ a ∧ d ∣ b) →
      st' ≤ st + 17 * m + 3 →
      Q ⟨[r, N 0, N 16, p, k, t, d, N a', N b', x, y], [h₁, h₂], st'⟩) →
    WP reference.stmt.reduce Q R ⟨[r, N 0, N 16, p, k, t, d, N a, N b, x, y], [h₁, h₂], st⟩ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a b x y st hm hQ
    wp_loop
    · refine take_spec _ _ _ fun st₁ h1 => ?_
      wp
      · refine ih (m - a) (by omega) a (b - a) _ _ _ (by omega) ?_
        intro a' b' x y st' h2 h3 h4
        refine hQ _ _ _ _ _ h2 (fun d => ?_) (by omega)
        rw [h3, and_comm, dvd_sub_iff (by omega), and_comm]
      · refine ih (m - b) (by omega) (a - b) b _ _ _ (by omega) ?_
        intro a' b' x y st' h2 h3 h4
        refine hQ _ _ _ _ _ h2 (fun d => ?_) (by omega)
        rw [h3, dvd_sub_iff (by omega)]
    · exact hQ _ _ _ _ _ (.inr (by omega)) (fun _ => Iff.rfl) (by omega)
    · exact hQ _ _ _ _ _ (.inl (by omega)) (fun _ => Iff.rfl) (by omega)

/-- The reference program answers every two numbers below 65,536 in at most
`17 (a + b) + 350` steps. -/
theorem reference_spec (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    ∃ f, (run reference.code f (init a b)).status = .halted ∧
      (run reference.code f (init a b)).steps ≤ 17 * (a + b) + 400 ∧
      Correct a b (run reference.code f (init a b)) := by
  wp_program reference
  have h1 : At (digits 16 a ++ digits 16 b) 0 16 a := at_front _
  have h2 : At (digits 16 a ++ digits 16 b) (16 + 0) 16 b := by
    have := (at_front (w := 16) (n := b) []).after (length_digits 16 a)
    rwa [List.append_nil] at this
  refine fetch_spec h1 16 0 _ _ _ rfl (.start (by simp)) fun t s st h3 h4 => ?_
  have hs := h3.len
  wp
  rw [h3.done ha]
  refine fetch_spec h2 16 0 _ _ _ rfl (.start hs) fun t s st' h5 h6 => ?_
  have hs := h5.len
  wp
  rw [h5.done hb]
  refine reduce_spec (a + b) a b _ _ _ (Nat.le_refl _) ?_
  intro a' b' x y st'' h7 h8 h9
  -- the number left divides both, and every number that divides both divides it
  have key : ∀ g : Nat, (∀ d, d ∣ g ↔ d ∣ a' ∧ d ∣ b') →
      g ∣ a ∧ g ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ∣ g := by
    intro g hg
    have := (h8 g).mp ((hg g).mp (Nat.dvd_refl g))
    exact ⟨this.1, this.2, fun d h1 h2 => (hg d).mpr ((h8 d).mpr ⟨h1, h2⟩)⟩
  wp <;> refine ⟨by simp only; omega, fun t ht _ => ?_⟩
  · subst h_1
    obtain ⟨k1, k2, k3⟩ := key b' (by simp)
    exact ⟨b', k1, k2, k3, ht 0 _ rfl⟩
  · obtain rfl : b' = 0 := by omega
    obtain ⟨k1, k2, k3⟩ := key a' (by simp)
    exact ⟨a', k1, k2, k3, ht 0 _ rfl⟩

end BetterBound.Problems.GreatestCommonDivisor
