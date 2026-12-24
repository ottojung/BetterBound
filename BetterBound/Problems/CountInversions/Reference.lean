import BetterBound.ExecTactic
import BetterBound.Problems.CountInversions.Task

/-!
# The reference program for `count-inversions`

It compares every number with every later one. To compare two numbers it counts up
from 0 until it meets one of them. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.CountInversions

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (count-inversions row)
  (define len (vector-length row))
  (define eight 8)
  (define pos 0)
  (define k 0)
  (define bit 0)
  (define digits 0)
  (define first 0)
  (define later 0)
  (define count 0)
  (define next 0)
  (define pairs 0)
  ; copy the 8 digits from pos on
  (define (fetch)
    (if (not (= k eight))
        (begin
          (set! bit (vector-ref row pos))
          (vector-set! digits k bit)
          (set! k (+ k 1))
          (set! pos (+ pos 1))
          (fetch))))
  ; count up to first or later. If later comes first, this pair counts
  (define (compare)
    (if (not (= count first))
        (if (= count later)
            (set! pairs (+ pairs 1))
            (begin
              (set! count (+ count 1))
              (compare)))))
  (define (each-later)
    (if (not (= pos len))
        (begin
          (set! k 0)
          (fetch)
          (set! later (vector->number digits))
          (set! count 0)
          (compare)
          (each-later))))
  (define (each-first)
    (if (not (= next len))
        (begin
          (set! pos next)
          (set! k 0)
          (fetch)
          (set! first (vector->number digits))
          (set! next pos)
          (each-later)
          (each-first))))
  (set! digits (make-vector eight 0))
  (each-first)
  pairs)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-- `fetch` with `m` more digits to copy. -/
theorem fetch_spec {x : List Bool} {p n : Nat} (hx : At x p 8 n) {l a b c d e : Val} {Q R} :
    ∀ m k t s st, k + m = 8 → Loaded 8 n k s →
    (∀ t s st', Loaded 8 n 8 s → st' ≤ st + 6 * m + 1 →
      Q ⟨[.vec 0, l, N 8, N (p + 8), N 8, t, .vec 1, a, b, c, d, e], [x, s], st'⟩) →
    WP reference.stmt.fetch Q R
      ⟨[.vec 0, l, N 8, N (p + k), N k, t, .vec 1, a, b, c, d, e], [x, s], st⟩ := by
  have hin := hx.inside
  intro m
  induction m with
  | zero =>
    intro k t s st hk hs hQ
    obtain rfl : k = 8 := by omega
    wp_loop
    exact hQ _ _ _ hs (by omega)
  | succ m ih =>
    intro k t s st hk hs hQ
    have hl := hs.len
    wp_loop
    exact ih (k + 1) _ _ _ (by omega) (hs.next hx (by omega)) fun t s st' h1 h2 =>
      hQ _ _ _ h1 (by omega)

/-- `compare` with `m` more to count up to `a`, the first number. -/
theorem compare_spec {x s : List Bool} {l p k t d : Val} {a b : Nat} {Q R} : ∀ m c e st,
    c + m = a → c ≤ b →
    (∀ c st', st' ≤ st + 4 * m + 4 →
      Q ⟨[.vec 0, l, N 8, p, k, t, .vec 1, N a, N b, c, d, N (e + if b < a then 1 else 0)],
        [x, s], st'⟩) →
    WP reference.stmt.compare Q R
      ⟨[.vec 0, l, N 8, p, k, t, .vec 1, N a, N b, N c, d, N e], [x, s], st⟩ := by
  intro m
  induction m with
  | zero =>
    intro c e st hc hb hQ
    obtain rfl : c = a := by omega
    rw [ite_eq_right (by omega)] at hQ
    wp_loop
    exact hQ _ (st + 1) (by omega)
  | succ m ih =>
    intro c e st hc hb hQ
    wp_loop
    · rw [ite_eq_left (by omega)] at hQ
      exact hQ _ _ (by omega)
    · exact ih _ _ _ (by omega) (by omega) fun c st' h => hQ _ _ (by omega)

/-- `each-later` with the numbers `ys` still to come. -/
theorem later_spec {xs : List Nat} (hxs : ∀ n ∈ xs, n < 256) {a : Nat} (ha : a < 256) {d : Val}
    {Q R} : ∀ ys i k t b c e s st,
    xs.drop i = ys → i + ys.length = xs.length → s.length = 8 →
    (∀ k t b c s st', s.length = 8 → st' ≤ st + 1098 * ys.length + 1 →
      Q ⟨[.vec 0, N (xs.length * 8), N 8, N (xs.length * 8), k, t, .vec 1, N a, b, c, d,
        N (e + smaller a ys)], [numbersRow 8 xs, s], st'⟩) →
    WP reference.stmt.«each-later» Q R
      ⟨[.vec 0, N (xs.length * 8), N 8, N (i * 8), k, t, .vec 1, N a, b, c, d, N e],
        [numbersRow 8 xs, s], st⟩ := by
  intro ys
  induction ys with
  | nil =>
    intro i k t b c e s st hy hi hs hQ
    simp only [List.length_nil] at hi hQ
    wp_loop
    wp_exact hQ _ _ _ _ s (st + 1) hs (by omega)
  | cons n ys ih =>
    intro i k t b c e s st hy hi hs hQ
    simp only [List.length_cons] at hi hQ
    have hlt : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons hlt] at hy
    injection hy with hn hy
    have hn' : n < 256 := hn ▸ hxs _ (List.getElem_mem hlt)
    have hx := at_numbersRow (w := 8) hlt
    rw [hn] at hx
    wp_loop
    refine fetch_spec hx 8 0 _ _ _ rfl (.start hs) fun t s st₁ h1 h2 => ?_
    have hs := h1.len
    wp
    rw [h1.done hn']
    refine compare_spec a 0 e _ (by omega) (by omega) fun c st₂ h3 => ?_
    wp
    rw [show i * 8 + 8 = (i + 1) * 8 by omega]
    refine ih _ _ _ _ _ _ _ _ hy (by omega) hs fun k t b c s st' h4 h5 => ?_
    have he : e + smaller a (n :: ys) = e + (if n < a then 1 else 0) + smaller a ys := by
      simp only [smaller, List.countP_cons, decide_eq_true_eq]; omega
    rw [he] at hQ
    exact hQ _ _ _ _ _ _ h4 (by omega)

/-- `each-first` with the numbers `ys` still to come. The bound on the steps is
stated twice over, because the pairs are half of the square. -/
theorem first_spec {xs : List Nat} (hxs : ∀ n ∈ xs, n < 256) {Q R} : ∀ ys i p k t a b c e s st,
    xs.drop i = ys → i + ys.length = xs.length → s.length = 8 →
    (∀ i p k t a b c s st', 2 * st' ≤ 2 * st + (1098 * ys.length + 0) * ys.length + 2 →
      Q ⟨[.vec 0, N (xs.length * 8), N 8, p, k, t, .vec 1, a, b, c, i, N (e + inversions ys)],
        [numbersRow 8 xs, s], st'⟩) →
    WP reference.stmt.«each-first» Q R
      ⟨[.vec 0, N (xs.length * 8), N 8, p, k, t, .vec 1, a, b, c, N (i * 8), N e],
        [numbersRow 8 xs, s], st⟩ := by
  intro ys
  induction ys with
  | nil =>
    intro i p k t a b c e s st hy hi hs hQ
    simp only [List.length_nil] at hi hQ
    wp_loop
    exact hQ _ _ _ _ _ _ _ _ (st + 1) (by omega)
  | cons n ys ih =>
    intro i p k t a b c e s st hy hi hs hQ
    have hsq : (1098 * (ys.length + 1) + 0) * (ys.length + 1) =
        (1098 * ys.length + 0) * ys.length + 2196 * ys.length + 1098 := by
      simp only [Nat.mul_add, Nat.add_mul]; omega
    simp only [List.length_cons] at hi hQ
    rw [hsq] at hQ
    have hlt : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons hlt] at hy
    injection hy with hn hy
    have hn' : n < 256 := hn ▸ hxs _ (List.getElem_mem hlt)
    have hx := at_numbersRow (w := 8) hlt
    rw [hn] at hx
    wp_loop
    refine fetch_spec hx 8 0 _ _ _ rfl (.start hs) fun t s st₁ h1 h2 => ?_
    have hs := h1.len
    wp
    rw [h1.done hn', show i * 8 + 8 = (i + 1) * 8 by omega]
    refine later_spec hxs hn' ys _ _ _ _ _ _ _ _ hy (by omega) hs fun k t b c s st₂ h3 h4 => ?_
    wp
    refine ih _ _ _ _ _ _ _ _ _ _ hy (by omega) h3 fun i p k t a b c s st' h5 => ?_
    rw [Nat.add_assoc] at hQ ⊢
    exact hQ _ _ _ _ _ _ _ _ _ (by omega)

/-- The reference program answers every list of n numbers in at most
`549 n² + 35` steps. -/
theorem reference_spec (xs : List Nat) (hxs : ∀ n ∈ xs, n < 256) :
    ∃ f, (run reference.code f (init xs)).status = .halted ∧
      (run reference.code f (init xs)).steps ≤ 549 * xs.length * xs.length + 35 ∧
      Correct xs (run reference.code f (init xs)) := by
  wp_program reference
  rw [length_numbersRow]
  refine first_spec hxs xs 0 _ _ _ _ _ _ _ _ _ rfl (by omega) (by simp) ?_
  intro i p k t a b c s st h
  have e : (1098 * xs.length + 0) * xs.length = 2 * (549 * xs.length * xs.length) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]; rfl
  wp
  refine ⟨by simp only; omega, fun t ht _ => ?_⟩
  rw [Correct, ht 0 _ rfl, Nat.zero_add]

end BetterBound.Problems.CountInversions
