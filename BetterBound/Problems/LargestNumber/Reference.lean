import BetterBound.ExecTactic
import BetterBound.Problems.LargestNumber.Task

/-!
# The reference program for `largest-number`

It reads the numbers one after another and remembers the largest so far. To
compare two numbers it counts up from 0 until it meets one of them. This file
uses only Lean's core library.
-/

namespace BetterBound.Problems.LargestNumber

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (largest-number row)
  (define len (vector-length row))
  (define eight 8)
  (define pos 0)
  (define k 0)
  (define bit 0)
  (define digits 0)
  (define number 0)
  (define count 0)
  (define best 0)
  ; copy the 8 digits from pos on
  (define (fetch)
    (if (not (= k eight))
        (begin
          (set! bit (vector-ref row pos))
          (vector-set! digits k bit)
          (set! k (+ k 1))
          (set! pos (+ pos 1))
          (fetch))))
  ; count up to number or best. If best comes first, number is larger
  (define (compare)
    (if (not (= count number))
        (if (= count best)
            (set! best number)
            (begin
              (set! count (+ count 1))
              (compare)))))
  (define (each)
    (if (not (= pos len))
        (begin
          (set! k 0)
          (fetch)
          (set! number (vector->number digits))
          (set! count 0)
          (compare)
          (each))))
  (set! digits (make-vector eight 0))
  (each)
  best)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-- `fetch` with `m` more digits to copy. -/
theorem fetch_spec {x : List Bool} {p n : Nat} (hx : At x p 8 n) {l a c b : Val} {Q R} :
    ∀ m k t s st, k + m = 8 → Loaded 8 n k s →
    (∀ t s st', Loaded 8 n 8 s → st' ≤ st + 6 * m + 1 →
      Q ⟨[.vec 0, l, N 8, N (p + 8), N 8, t, .vec 1, a, c, b], [x, s], st'⟩) →
    WP reference.stmt.fetch Q R
      ⟨[.vec 0, l, N 8, N (p + k), N k, t, .vec 1, a, c, b], [x, s], st⟩ := by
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

/-- `compare` with `m` more to count up to `n`. -/
theorem compare_spec {x s : List Bool} {l p k t : Val} {n : Nat} {Q R} : ∀ m c b st, c + m = n →
    c ≤ b → (∀ c st', st' ≤ st + 4 * m + 4 →
      Q ⟨[.vec 0, l, N 8, p, k, t, .vec 1, N n, c, N (max b n)], [x, s], st'⟩) →
    WP reference.stmt.compare Q R
      ⟨[.vec 0, l, N 8, p, k, t, .vec 1, N n, N c, N b], [x, s], st⟩ := by
  intro m
  induction m with
  | zero =>
    intro c b st hc hb hQ
    obtain rfl : c = n := by omega
    wp_loop
    wp_exact hQ _ (st + 1) (by omega)
  | succ m ih =>
    intro c b st hc hb hQ
    wp_loop
    · wp_exact hQ _ (st + 4) (by omega)
    · exact ih _ _ _ (by omega) (by omega) fun c st' h => hQ _ _ (by omega)

/-- `each` with the numbers `ys` still to come. -/
theorem each_spec {xs : List Nat} (hxs : ∀ n ∈ xs, n < 256) {Q R} : ∀ ys i k t n c b s st,
    xs.drop i = ys → i + ys.length = xs.length → s.length = 8 →
    (∀ k t n c b' s st', b' = max b (largest ys) → st' ≤ st + 1098 * ys.length + 1 →
      Q ⟨[.vec 0, N (xs.length * 8), N 8, N (xs.length * 8), k, t, .vec 1, n, c, N b'],
        [numbersRow 8 xs, s], st'⟩) →
    WP reference.stmt.each Q R
      ⟨[.vec 0, N (xs.length * 8), N 8, N (i * 8), k, t, .vec 1, n, c, N b],
        [numbersRow 8 xs, s], st⟩ := by
  intro ys
  induction ys with
  | nil =>
    intro i k t n c b s st hy hi hs hQ
    simp only [List.length_nil] at hi hQ
    wp_loop
    wp_exact hQ _ _ _ _ b _ (st + 1) (Nat.max_eq_left (Nat.zero_le b)).symm (by omega)
  | cons n ys ih =>
    intro i k t n' c b s st hy hi hs hQ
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
    refine compare_spec n 0 b _ (by omega) (by omega) fun c st₂ h3 => ?_
    wp
    rw [show i * 8 + 8 = (i + 1) * 8 by omega]
    refine ih _ _ _ _ _ _ _ _ hy (by omega) hs fun k t n c b' s st' h4 h5 => ?_
    exact hQ _ _ _ _ _ _ _ (by rw [h4, largest]; omega) (by omega)

/-- The reference program answers every list of n numbers in at most
`1098 n + 30` steps. -/
theorem reference_spec (xs : List Nat) (hxs : ∀ n ∈ xs, n < 256) :
    ∃ f, (run reference.code f (init xs)).status = .halted ∧
      (run reference.code f (init xs)).steps ≤ 1098 * xs.length + 30 ∧
      Correct xs (run reference.code f (init xs)) := by
  wp_program reference
  rw [length_numbersRow]
  refine each_spec hxs xs 0 _ _ _ _ _ _ _ rfl (by omega) (by simp) ?_
  intro k t n c b s st h1 h2
  wp
  refine ⟨by simp only; omega, fun t ht _ => ?_⟩
  rw [Correct, ht 0 _ rfl, h1, Nat.zero_max]

end BetterBound.Problems.LargestNumber
