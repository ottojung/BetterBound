import BetterBound.ExecTactic
import BetterBound.Problems.Rows
import BetterBound.Problems.ThreeFriends.Task

/-!
# The reference program for `three-friends`

It goes through all v · v · v choices of three people, and looks up the three
bits for each. It never stops early. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.ThreeFriends

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (three-friends row)
  (define v 0)
  (define bit 0)
  (define one 1)
  (define a 0)
  (define b 0)
  (define c 0)
  ; the cells for a and the first person, a and b, a and c, and b and c
  (define row-a 0)
  (define a-b 0)
  (define a-c 0)
  (define b-c 0)
  (define known 0)
  (define found 0)
  ; v := the number of 1s before the first 0
  (define (count)
    (set! bit (vector-ref row v))
    (if (= bit one)
        (begin
          (set! v (+ v 1))
          (count))))
  (define (third)
    (if (not (= c v))
        (begin
          (if (= known one)
              (begin
                (set! bit (vector-ref row a-c))
                (if (= bit one)
                    (begin
                      (set! bit (vector-ref row b-c))
                      (if (= bit one)
                          (set! found 1))))))
          (set! c (+ c 1))
          (set! a-c (+ a-c 1))
          (set! b-c (+ b-c 1))
          (third))))
  (define (second)
    (if (not (= b v))
        (begin
          (set! known (vector-ref row a-b))
          (set! c 0)
          (set! a-c row-a)
          (third)
          (set! b (+ b 1))
          (set! a-b (+ a-b 1))
          (second))))
  (define (first)
    (if (not (= a v))
        (begin
          (set! b 0)
          (set! b-c (+ v 1))
          (second)
          (set! row-a a-b)
          (set! a (+ a 1))
          (first))))
  (count)
  (set! a-b (+ v 1))
  (set! row-a a-b)
  (first)
  found)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-! ## The row -/

/-- What the program relies on: the row starts with `v` 1s and a 0, and then the
bit for `a` and `b` says `K a b`. -/
structure Table (x : List Bool) (v : Nat) (K : Nat → Nat → Prop) : Prop where
  ones : ∀ i, i < v → bit x i = 1
  zero : bit x v = 0
  short : v < x.length
  cell : ∀ a b, a < v → b < v → (bit x (v + 1 + a * v + b) = 1 ↔ K a b)
  inside : ∀ a b, a < v → b < v → v + 1 + a * v + b < x.length

theorem table_row (v : Nat) (r : List Bool) :
    Table (List.replicate v true ++ false :: table v r) v fun a b => knows v r a b = true := by
  have hl : (table v r).length = v * v := by
    unfold table; rw [length_pieces (w := v) (by simp)]; simp
  have get : ∀ k, (List.replicate v true ++ false :: table v r)[v + 1 + k]? = (table v r)[k]? := by
    intro k
    rw [List.getElem?_append_right (by simp; omega)]
    simp [show v + 1 + k - v = k + 1 by omega]
  refine ⟨fun i hi => ?_, ?_, by simp, fun a b ha hb => ?_, fun a b ha hb => ?_⟩
  · rw [bit_eq_one, List.getElem?_append_left (by simpa using hi)]; simp [hi]
  · rw [bit_eq_zero, List.getElem?_append_right (by simp)]; simp
  · rw [bit_eq_one, Nat.add_assoc, get, table, getElem?_pieces (w := v) (by simp) _ _ _ hb]
    simp [ha, hb]
  · have := index_lt ha hb
    simp only [List.length_append, List.length_replicate, List.length_cons, hl]; omega

/-! ## The loops -/

section Loops

variable {x : List Bool} {v : Nat} {K : Nat → Nat → Prop} (T : Table x v K) {Q R : Env → Prop}
include T

theorem count_spec {a b c ra ab ac bc kn f : Val} : ∀ k i t st, i + k = v →
    (∀ t st', st' ≤ st + 4 * k + 3 →
      Q ⟨[.vec 0, N v, t, N 1, a, b, c, ra, ab, ac, bc, kn, f], [x], st'⟩) →
    WP reference.stmt.count Q R
      ⟨[.vec 0, N i, t, N 1, a, b, c, ra, ab, ac, bc, kn, f], [x], st⟩ := by
  have hs := T.short
  intro k
  induction k with
  | zero =>
    intro i t st hi hQ
    obtain rfl : i = v := by omega
    have := T.zero
    wp_loop
    exact hQ _ _ (by omega)
  | succ k ih =>
    intro i t st hi hQ
    have := T.ones i (by omega)
    wp_loop
    exact ih _ _ _ (by omega) fun t st' h => hQ _ _ (by omega)

/-- `third` with `k` more people to try for c. -/
theorem third_spec {a b kn : Nat} {ra ab : Val} (ha : a < v) (hb : b < v)
    (hkn : kn = 1 ↔ K a b) : ∀ k c t ac bc f st, c + k = v → ac = v + 1 + a * v + c →
    bc = v + 1 + b * v + c → f ≤ 1 →
    (∀ c' t ac f' st', f' ≤ 1 →
      (f' = 1 ↔ f = 1 ∨ ∃ e, c ≤ e ∧ e < v ∧ K a b ∧ K a e ∧ K b e) → st' ≤ st + 11 * k + 1 →
      Q ⟨[.vec 0, N v, t, N 1, N a, N b, c', ra, ab, ac, N (v + 1 + (b + 1) * v), N kn, N f'],
        [x], st'⟩) →
    WP reference.stmt.third Q R ⟨[.vec 0, N v, t, N 1, N a, N b, N c, ra, ab, N ac, N bc, N kn, N f],
      [x], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro c t ac bc f st hc hac hbc hf hQ
    obtain rfl : c = v := by omega
    obtain rfl : bc = c + 1 + (b + 1) * c := by rw [Nat.succ_mul]; omega
    wp_loop
    refine hQ _ _ _ _ _ hf ⟨.inl, ?_⟩ (by omega)
    rintro (h | ⟨e, h1, h2, -⟩)
    · exact h
    · omega
  | succ k ih =>
    intro c t ac bc f st hc hac hbc hf hQ
    have hcv : c < v := by omega
    have i1 := T.inside a c ha hcv
    have i2 := T.inside b c hb hcv
    have hK : (c < v ∧ K a b ∧ K a c ∧ K b c) ↔ (kn = 1 ∧ bit x ac = 1 ∧ bit x bc = 1) := by
      rw [hac, hbc, T.cell a c ha hcv, T.cell b c hb hcv, hkn]
      exact ⟨fun h => h.2, fun h => ⟨hcv, h⟩⟩
    rw [← hac] at i1
    rw [← hbc] at i2
    wp_loop <;> refine ih _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) ?_ <;>
      intro c' t ac' f' st' h1 h2 h3 <;> refine hQ _ _ _ _ _ h1 ?_ (by clear h2; omega) <;>
      rw [h2, exists_from (b := c), hK] <;> clear ih hQ h2 hK hac hbc hkn hc <;> simp [*]

/-- `second` with `k` more people to try for b. -/
theorem second_spec {a : Nat} (ha : a < v) : ∀ k b t c ab ac bc kn f st, b + k = v →
    ab = v + 1 + a * v + b → bc = v + 1 + b * v → f ≤ 1 →
    (∀ t c ac bc kn f' st', f' ≤ 1 →
      (f' = 1 ↔ f = 1 ∨ ∃ d, b ≤ d ∧ d < v ∧ ∃ e, e < v ∧ K a d ∧ K a e ∧ K d e) →
      st' ≤ st + (11 * v + 8) * k + 1 →
      Q ⟨[.vec 0, N v, t, N 1, N a, N v, c, N (v + 1 + a * v), N (v + 1 + (a + 1) * v), ac, bc, kn,
        N f'], [x], st'⟩) →
    WP reference.stmt.second Q R ⟨[.vec 0, N v, t, N 1, N a, N b, c, N (v + 1 + a * v), N ab, ac,
      N bc, kn, N f], [x], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro b t c ab ac bc kn f st hb hab hbc hf hQ
    obtain rfl : b = v := by omega
    obtain rfl : ab = b + 1 + (a + 1) * b := by rw [Nat.succ_mul]; omega
    wp_loop
    refine hQ _ _ _ _ _ _ _ hf ⟨.inl, ?_⟩ (by omega)
    rintro (h | ⟨d, h1, h2, -⟩)
    · exact h
    · omega
  | succ k ih =>
    intro b t c ab ac bc kn f st hb hab hbc hf hQ
    have hbv : b < v := by omega
    have i1 := T.inside a b ha hbv
    have hk := T.cell a b ha hbv
    rw [← hab] at i1 hk
    rw [Nat.mul_succ] at hQ
    wp_loop
    refine third_spec T ha hbv hk v 0 _ _ _ _ _ (by omega) rfl hbc hf ?_
    intro c' t ac' f₁ st₁ h1 h2 h3
    wp
    refine ih _ _ _ _ _ _ _ _ _ (by omega) (by omega) rfl h1 ?_
    intro t c ac bc kn f' st' h4 h5 h6
    refine hQ _ _ _ _ _ _ _ h4 ?_ (by clear h2 h5; omega)
    rw [h5, h2, exists_from (b := b), or_assoc]
    simp [hbv]

/-- `first` with `k` more people to try for a. -/
theorem first_spec : ∀ k a t b c ra ac bc kn f st, a + k = v →
    ra = v + 1 + a * v → f ≤ 1 →
    (∀ t b c ra ab ac bc kn f' st', f' ≤ 1 →
      (f' = 1 ↔ f = 1 ∨ ∃ i, a ≤ i ∧ i < v ∧ ∃ d, d < v ∧ ∃ e, e < v ∧ K i d ∧ K i e ∧ K d e) →
      st' ≤ st + ((11 * v + 8) * v + 9) * k + 1 →
      Q ⟨[.vec 0, N v, t, N 1, N v, b, c, ra, ab, ac, bc, kn, N f'], [x], st'⟩) →
    WP reference.stmt.first Q R ⟨[.vec 0, N v, t, N 1, N a, b, c, N ra, N ra, ac, bc, kn, N f],
      [x], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro a t b c ra ac bc kn f st ha hra hf hQ
    obtain rfl : a = v := by omega
    wp_loop
    refine hQ _ _ _ _ _ _ _ _ _ _ hf ⟨.inl, ?_⟩ (by omega)
    rintro (h | ⟨d, h1, h2, -⟩)
    · exact h
    · omega
  | succ k ih =>
    intro a t b c ra ac bc kn f st ha hra hf hQ
    have hav : a < v := by omega
    subst hra
    rw [Nat.mul_succ] at hQ
    wp_loop
    refine second_spec T hav v 0 _ _ _ _ _ _ _ _ (by omega) rfl (by omega) hf ?_
    intro t c ac bc kn f₁ st₁ h1 h2 h3
    wp
    refine ih _ _ _ _ _ _ _ _ _ _ (by omega) rfl h1 ?_
    intro t b c ra ab ac bc kn f' st' h4 h5 h6
    refine hQ _ _ _ _ _ _ _ _ _ _ h4 ?_ (by clear h2 h5; omega)
    rw [h5, h2, exists_from (b := a), or_assoc]
    simp [hav]

end Loops

/-- The reference program answers every group of v people in at most
`11 v³ + 8 v² + 14 v + 24` steps. -/
theorem reference_spec (v : Nat) (r : List Bool) :
    ∃ f, (run reference.code f (init v r)).status = .halted ∧
      (run reference.code f (init v r)).steps ≤ ((11 * v + 8) * v + 14) * v + 24 ∧
      Correct v r (run reference.code f (init v r)) := by
  have T := table_row v r
  have e : ((11 * v + 8) * v + 14) * v = ((11 * v + 8) * v + 9) * v + 5 * v := by
    rw [← Nat.add_mul]
  rw [e]
  wp_program reference
  refine count_spec T v 0 _ _ (by omega) fun t st h => ?_
  wp
  refine first_spec T v 0 _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) ?_
  intro t b c ra ab ac bc kn f st h1 h2 h3
  wp
  refine ⟨by clear h2; simp only; omega, fun t ht _ => flag_answers h1 ?_ (ht 0 _ rfl)⟩
  rw [h2]
  constructor
  · rintro (h | ⟨i, -, hi, d, hd, e, he, h⟩)
    · omega
    · exact ⟨i, d, e, hi, hd, he, h⟩
  · rintro ⟨i, d, e, hi, hd, he, h⟩
    exact .inr ⟨i, by omega, hi, d, hd, e, he, h⟩

end BetterBound.Problems.ThreeFriends
