import BetterBound.ExecTactic
import BetterBound.Problems.Palindrome.Task

/-!
# The reference program for `palindrome`

It goes along the row from both ends at once, all the way, and compares the two
bits each time. It never stops early. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Palindrome

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (palindrome row)
  (define n (vector-length row))
  (define i 0)
  (define j 0)
  (define a 0)
  (define b 0)
  (define same 1)
  ; i goes up from the start, and j goes down from the end
  (define (scan)
    (if (not (= i n))
        (begin
          (set! j (- j 1))
          (set! a (vector-ref row i))
          (set! b (vector-ref row j))
          (if (not (= a b))
              (set! same 0))
          (set! i (+ i 1))
          (scan))))
  (set! j n)
  (scan)
  same)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-- `scan` with `k` rounds left: `same` stays 1 only if the last `k` bits, read
forwards, are the first `k` bits, read backwards. -/
theorem scan_spec {x : List Bool} {Q R} : ∀ k i a b s st, i + k = x.length → s ≤ 1 →
    (∀ a b s' st', s' ≤ 1 → (s' = 1 ↔ s = 1 ∧ ∀ t, t < k → bit x (x.length - 1 - t) = bit x t) →
      st' ≤ st + 9 * k + 1 →
      Q ⟨[.vec 0, N x.length, N x.length, N 0, a, b, N s'], [x], st'⟩) →
    WP reference.stmt.scan Q R ⟨[.vec 0, N x.length, N i, N k, a, b, N s], [x], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro i a b s st hi hs hQ
    obtain rfl : i = x.length := by omega
    wp_loop
    exact hQ _ _ _ _ hs (by simp) (by omega)
  | succ k ih =>
    intro i a b s st hi hs hQ
    have hik : i = x.length - 1 - k := by omega
    wp_loop <;> subst hik <;> refine ih _ _ _ _ _ (by omega) (by omega) ?_ <;>
      intro a b s' st' h1 h2 h3 <;> refine hQ _ _ _ _ h1 ?_ (by omega) <;> rw [h2]
    · simp only [Nat.lt_succ_iff_lt_or_eq]
      constructor
      · intro h; omega
      · rintro ⟨-, h⟩
        exact absurd (h k (Or.inr rfl)) (by assumption)
    · simp only [Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨h, h'⟩
        refine ⟨h, fun t ht => ht.elim (h' t) ?_⟩
        rintro rfl; assumption
      · exact fun ⟨h, h'⟩ => ⟨h, fun t ht => h' t (Or.inl ht)⟩

theorem bits_iff (x : List Bool) :
    (∀ t, t < x.length → bit x (x.length - 1 - t) = bit x t) ↔ x.reverse = x := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro t h1 h2
    have := h t h2
    simp only [bit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      List.getElem?_eq_getElem (show x.length - 1 - t < x.length by omega)] at this
    rw [List.getElem_reverse]
    revert this
    cases x[t] <;> cases x[x.length - 1 - t] <;> simp
  · intro h t ht
    have : x[x.length - 1 - t]? = x[t]? := by
      conv => rhs; rw [← h]
      rw [List.getElem?_reverse ht]
    simp [bit, List.getD_eq_getElem?_getD, this]

/-- The reference program answers every row of n bits in at most `9 n + 10`
steps. -/
theorem reference_spec (x : List Bool) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 9 * x.length + 10 ∧
      Correct x (run reference.code f (init x)) := by
  wp_program reference
  refine scan_spec x.length 0 _ _ 1 _ (by omega) (by omega) ?_
  intro a b s st h1 h2 h3
  wp
  exact ⟨by simp only; omega, fun t h _ => flag_answers h1 (by simp [h2, bits_iff]) (h 0 _ rfl)⟩

end BetterBound.Problems.Palindrome
