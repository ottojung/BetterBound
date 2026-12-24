import BetterBound.ExecTactic
import BetterBound.Problems.LookUp.Task

/-!
# The reference program for `look-up`

It compares the number with every number of the list, one after another. It makes
no use of the order, and never stops early. This file uses only Lean's core
library.
-/

namespace BetterBound.Problems.LookUp

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (look-up row)
  (define len (vector-length row))
  (define ten 10)
  (define pos 0)
  (define k 0)
  (define bit 0)
  (define digits 0)
  (define wanted 0)
  (define number 0)
  (define found 0)
  ; copy the 10 digits from pos on
  (define (fetch)
    (if (not (= k ten))
        (begin
          (set! bit (vector-ref row pos))
          (vector-set! digits k bit)
          (set! k (+ k 1))
          (set! pos (+ pos 1))
          (fetch))))
  (define (each)
    (if (not (= pos len))
        (begin
          (set! k 0)
          (fetch)
          (set! number (vector->number digits))
          (if (= number wanted)
              (set! found 1))
          (each))))
  (set! digits (make-vector ten 0))
  (fetch)
  (set! wanted (vector->number digits))
  (each)
  found)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-- `fetch` with `m` more digits to copy. -/
theorem fetch_spec {x : List Bool} {p n : Nat} (hx : At x p 10 n) {l a b c : Val} {Q R} :
    ∀ m k t s st, k + m = 10 → Loaded 10 n k s →
    (∀ t s st', Loaded 10 n 10 s → st' ≤ st + 6 * m + 1 →
      Q ⟨[.vec 0, l, N 10, N (p + 10), N 10, t, .vec 1, a, b, c], [x, s], st'⟩) →
    WP reference.stmt.fetch Q R
      ⟨[.vec 0, l, N 10, N (p + k), N k, t, .vec 1, a, b, c], [x, s], st⟩ := by
  have hin := hx.inside
  intro m
  induction m with
  | zero =>
    intro k t s st hk hs hQ
    obtain rfl : k = 10 := by omega
    wp_loop
    exact hQ _ _ _ hs (by omega)
  | succ m ih =>
    intro k t s st hk hs hQ
    have hl := hs.len
    wp_loop
    exact ih (k + 1) _ _ _ (by omega) (hs.next hx (by omega)) fun t s st' h1 h2 =>
      hQ _ _ _ h1 (by omega)

/-- `each` with the numbers `ys` still to come. -/
theorem each_spec {xs : List Nat} (hxs : ∀ n ∈ xs, n < 1024) {w : Nat} {Q R} :
    ∀ ys i k t n f s st, xs.drop i = ys → i + ys.length = xs.length → s.length = 10 → f ≤ 1 →
    (∀ k t n f' s st', f' ≤ 1 → (f' = 1 ↔ f = 1 ∨ w ∈ ys) → st' ≤ st + 87 * ys.length + 1 →
      Q ⟨[.vec 0, N (xs.length * 10), N 10, N (xs.length * 10), k, t, .vec 1, N w, n, N f'],
        [numbersRow 10 xs, s], st'⟩) →
    WP reference.stmt.each Q R
      ⟨[.vec 0, N (xs.length * 10), N 10, N (i * 10), k, t, .vec 1, N w, n, N f],
        [numbersRow 10 xs, s], st⟩ := by
  intro ys
  induction ys with
  | nil =>
    intro i k t n f s st hy hi hs hf hQ
    simp only [List.length_nil] at hi hQ
    wp_loop
    wp_exact hQ _ _ _ f _ (st + 1) hf (by simp) (by omega)
  | cons n ys ih =>
    intro i k t v f s st hy hi hs hf hQ
    simp only [List.length_cons] at hi hQ
    have hlt : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons hlt] at hy
    injection hy with hn hy
    have hn' : n < 1024 := hn ▸ hxs _ (List.getElem_mem hlt)
    have hx := at_numbersRow (w := 10) hlt
    rw [hn] at hx
    wp_loop
    refine fetch_spec hx 10 0 _ _ _ rfl (.start hs) fun t s st₁ h1 h2 => ?_
    have hs := h1.len
    wp <;> rw [show i * 10 + 10 = (i + 1) * 10 by omega] <;> rw [h1.done hn'] at h_2 <;>
      refine ih _ _ _ _ _ _ _ hy (by omega) hs (by omega) fun k t v f' s st' h4 h5 h6 => ?_ <;>
      refine hQ _ _ _ _ _ _ h4 ?_ (by clear h5; omega) <;> rw [h5, List.mem_cons]
    · simp [h_2]
    · have : w ≠ n := fun h => h_2 h.symm
      simp [this]

/-- The reference program answers every list of m numbers in at most
`87 m + 130` steps. -/
theorem reference_spec (n : Nat) (xs : List Nat) (hn : n < 1024) (hxs : ∀ n ∈ xs, n < 1024) :
    ∃ f, (run reference.code f (init n xs)).status = .halted ∧
      (run reference.code f (init n xs)).steps ≤ 87 * xs.length + 125 ∧
      Correct n xs (run reference.code f (init n xs)) := by
  have hall : ∀ m ∈ n :: ordered xs, m < 1024 := by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hn
    · exact hxs m (List.mem_mergeSort.mp hm)
  have hl : (ordered xs).length = xs.length := List.length_mergeSort _
  wp_program reference
  refine fetch_spec (at_numbersRow (w := 10) (i := 0) (xs := n :: ordered xs) (by simp)) 10 0 _ _ _
    rfl (.start (by simp)) fun t s st h1 h2 => ?_
  have hs := h1.len
  wp
  rw [length_numbersRow, h1.done hn]
  refine each_spec hall (ordered xs) 1 _ _ _ _ _ _ rfl (by simp; omega) hs (by omega) ?_
  intro k t m f s st' h4 h5 h6
  wp
  exact ⟨by clear h5; simp only; omega,
    fun t ht _ => flag_answers h4 (by rw [h5]; simp) (ht 0 _ rfl)⟩

end BetterBound.Problems.LookUp
