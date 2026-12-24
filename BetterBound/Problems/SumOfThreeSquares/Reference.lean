import BetterBound.ExecTactic
import BetterBound.Problems.SumOfThreeSquares.Task

/-!
# The reference program for `sum-of-three-squares`

It tries every first square that fits into n, for each one every second square
that fits into the rest, and then looks whether what is left is a square. The
squares are 1, 3, 5, 7, … apart, so it takes these numbers away one after
another, one unit at a time. It never stops early. This file uses only Lean's
core library.
-/

namespace BetterBound.Problems.SumOfThreeSquares

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (sum-of-three-squares n)
  (define zero 0)
  (define odd-a 1)
  (define rest 0)
  (define odd-b 1)
  (define left 0)
  (define odd-c 1)
  (define k 0)
  (define found 0)
  ; take k away from left, one at a time, and stop when either is used up
  (define (take)
    (if (not (= k zero))
        (if (not (= left zero))
            (begin
              (set! left (- left 1))
              (set! k (- k 1))
              (take)))))
  ; is left a square? Take away 1, 3, 5, ... until nothing or too little is left
  (define (third)
    (if (= left zero)
        (set! found 1)
        (begin
          (set! k odd-c)
          (take)
          (set! odd-c (+ odd-c 2))
          (if (= k zero)
              (third)))))
  ; try every second square that fits into rest
  (define (second)
    (set! left rest)
    (set! odd-c 1)
    (third)
    (set! left rest)
    (set! k odd-b)
    (take)
    (if (= k zero)
        (begin
          (set! rest left)
          (set! odd-b (+ odd-b 2))
          (second))))
  ; try every first square that fits into n
  (define (first)
    (set! rest n)
    (set! odd-b 1)
    (second)
    (set! left n)
    (set! k odd-a)
    (take)
    (if (= k zero)
        (begin
          (set! n left)
          (set! odd-a (+ odd-a 2))
          (first))))
  (first)
  found)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-! ## Squares -/

theorem succ_sq (b : Nat) : (b + 1) * (b + 1) = b * b + (2 * b + 1) := by
  simp only [Nat.succ_mul, Nat.mul_succ]; omega

/-- Every number from `b` on is `b` itself or from `b + 1` on. -/
theorem exists_from {p : Nat → Prop} {b : Nat} :
    (∃ e, b ≤ e ∧ p e) ↔ p b ∨ ∃ e, b + 1 ≤ e ∧ p e := by
  constructor
  · rintro ⟨e, h, he⟩
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact .inr ⟨e, h, he⟩
    · exact .inl he
  · rintro (h | ⟨e, h, he⟩)
    · exact ⟨b, Nat.le_refl _, h⟩
    · exact ⟨e, by omega, he⟩

/-- No square from `b + 1` on fits into a number below the square of `b + 1`. -/
theorem none_from {b m : Nat} (h : m < b * b + (2 * b + 1)) (e x : Nat) (he : b + 1 ≤ e) :
    e * e + x ≠ m := by
  have := Nat.mul_le_mul he he
  rw [succ_sq] at this
  omega

theorem exists_root (n : Nat) : ∃ s, s * s ≤ n ∧ n < s * s + (2 * s + 1) := by
  induction n with
  | zero => exact ⟨0, by omega, by omega⟩
  | succ n ih =>
    obtain ⟨s, h1, h2⟩ := ih
    by_cases h : n + 1 = s * s + (2 * s + 1)
    · exact ⟨s + 1, by rw [succ_sq]; omega, by rw [succ_sq]; omega⟩
    · exact ⟨s, by omega, by omega⟩

/-! ## The loops -/

theorem take_spec {a b c d e f : Val} {Q R} : ∀ k n st,
    (∀ st', st' ≤ st + 5 * min n k + 1 + 2 * min 1 (k - n) →
      Q ⟨[a, N 0, b, c, d, N (n - k), e, N (k - n), f], [], st'⟩) →
    WP reference.stmt.take Q R ⟨[a, N 0, b, c, d, N n, e, N k, f], [], st⟩ := by
  intro k
  induction k with
  | zero => intro n st hQ; wp_loop; wp_exact hQ (st + 1) (by omega)
  | succ k ih =>
    intro n st hQ
    match n with
    | 0 => wp_loop; wp_exact hQ (st + 3) (by omega)
    | n + 1 => wp_loop; exact ih _ _ fun st' h => by wp_exact hQ st' (by omega)

/-- `third` finds out whether `m` is a square, when the first `c` odd numbers have
been taken away from it and leave `l`. -/
theorem third_spec {m : Nat} {a b r d : Val} {Q R} : ∀ l c k f st, l + c * c = m → f ≤ 1 →
    (∀ l' o k f' st', f' ≤ 1 → (f' = 1 ↔ f = 1 ∨ ∃ e, c ≤ e ∧ e * e = m) →
      st' ≤ st + 12 * l + 11 → Q ⟨[a, N 0, b, r, d, l', o, k, N f'], [], st'⟩) →
    WP reference.stmt.third Q R ⟨[a, N 0, b, r, d, N l, N (2 * c + 1), k, N f], [], st⟩ := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro c k f st hm hf hQ
    have hs := succ_sq c
    wp_loop
    · exact hQ _ _ _ _ _ (by omega) (iff_of_true rfl (.inr ⟨c, Nat.le_refl _, by omega⟩)) (by omega)
    · refine take_spec _ _ _ fun st' h => ?_
      have hc : c * c ≠ m := by omega
      wp
      · refine ih (l - (2 * c + 1)) (by omega) (c + 1) _ _ _ (by omega) hf ?_
        intro l' o k f' st'' h1 h2 h3
        refine hQ _ _ _ _ _ h1 ?_ (by clear h2; omega)
        rw [h2, exists_from (b := c)]
        simp [hc]
      · refine hQ _ _ _ _ _ hf ?_ (by omega)
        rw [exists_from (b := c)]
        have : ¬ ∃ e, c + 1 ≤ e ∧ e * e = m := by
          rintro ⟨e, h1, h2⟩; exact none_from (m := m) (by omega) e 0 h1 h2
        simp [hc, this]

/-- `second` finds out whether `m` is a sum of two squares, the first of them at
least that of `b`, where `r` is what the square of `b` leaves of `m`. At most `j`
more squares fit. -/
theorem second_spec {m s : Nat} (hs : m < s * s + (2 * s + 1)) {a oa : Val} {Q R} :
    ∀ j b r l o k f st, r + b * b = m → s + 1 ≤ b + j → f ≤ 1 →
    (∀ r ob l o k f' st', f' ≤ 1 → (f' = 1 ↔ f = 1 ∨ ∃ e, b ≤ e ∧ ∃ c, e * e + c * c = m) →
      st' ≤ st + (17 * m + 23) * j → Q ⟨[a, N 0, oa, r, ob, l, o, k, N f'], [], st'⟩) →
    WP reference.stmt.second Q R ⟨[a, N 0, oa, N r, N (2 * b + 1), l, o, k, N f], [], st⟩ := by
  intro j
  induction j with
  | zero =>
    intro b r l o k f st hm hj hf hQ
    exact absurd hm (by have := none_from hs b r (by omega); omega)
  | succ j ih =>
    intro b r l o k f st hm hj hf hQ
    have hs := succ_sq b
    simp only [Nat.mul_succ] at hQ
    wp_loop
    refine third_spec (m := r) r 0 _ _ _ (by omega) hf fun l' o k f₁ st₁ h1 h2 h3 => ?_
    have h2 : f₁ = 1 ↔ f = 1 ∨ ∃ c, b * b + c * c = m := by
      rw [h2]
      constructor <;> rintro (h | ⟨c, h⟩)
      · exact .inl h
      · exact .inr ⟨c, by omega⟩
      · exact .inl h
      · exact .inr ⟨c, by omega, by omega⟩
    wp
    refine take_spec _ _ _ fun st₂ h => ?_
    wp
    · refine ih (b + 1) (r - (2 * b + 1)) _ _ _ _ _ (by omega) (by omega) h1 ?_
      intro r ob l o k f' st' h4 h5 h6
      refine hQ _ _ _ _ _ _ _ h4 ?_ (by clear h5 h2; omega)
      rw [h5, h2, exists_from (b := b), or_assoc]
    · refine hQ _ _ _ _ _ _ _ h1 ?_ (by clear h2; omega)
      rw [h2, exists_from (b := b)]
      have : ¬ ∃ e, b + 1 ≤ e ∧ ∃ c, e * e + c * c = m := by
        rintro ⟨e, h1, c, h2⟩; exact none_from (m := m) (by omega) e _ h1 h2
      simp [this]

/-- `first` finds out whether `m` is a sum of three squares, the first of them at
least that of `a`, where `n` is what the square of `a` leaves of `m`. -/
theorem first_spec {m s : Nat} (hs : m < s * s + (2 * s + 1)) {Q R} :
    ∀ j a n r ob l o k f st, n + a * a = m → s + 1 ≤ a + j → f ≤ 1 →
    (∀ n oa r ob l o k f' st', f' ≤ 1 →
      (f' = 1 ↔ f = 1 ∨ ∃ e, a ≤ e ∧ ∃ b c, e * e + b * b + c * c = m) →
      st' ≤ st + ((17 * m + 23) * (s + 1) + 5 * m + 12) * j →
      Q ⟨[n, N 0, oa, r, ob, l, o, k, N f'], [], st'⟩) →
    WP reference.stmt.first Q R ⟨[N n, N 0, N (2 * a + 1), r, ob, l, o, k, N f], [], st⟩ := by
  intro j
  induction j with
  | zero =>
    intro a n r ob l o k f st hm hj hf hQ
    exact absurd hm (by have := none_from hs a n (by omega); omega)
  | succ j ih =>
    intro a n r ob l o k f st hm hj hf hQ
    have hs' := succ_sq a
    have hc : (17 * n + 23) * (s + 1) ≤ (17 * m + 23) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_succ] at hQ
    wp_loop
    refine second_spec (m := n) (s := s) (by omega) (s + 1) 0 n _ _ _ _ _ (by omega) (by omega) hf ?_
    intro r ob l o k f₁ st₁ h1 h2 h3
    have h2 : f₁ = 1 ↔ f = 1 ∨ ∃ b c, a * a + b * b + c * c = m := by
      rw [h2]
      constructor <;> rintro (h | ⟨b, h⟩)
      · exact .inl h
      · obtain ⟨-, c, h⟩ := h; exact .inr ⟨b, c, by omega⟩
      · exact .inl h
      · obtain ⟨c, h⟩ := h; exact .inr ⟨b, by omega, c, by omega⟩
    wp
    refine take_spec _ _ _ fun st₂ h => ?_
    wp
    · refine ih (a + 1) (n - (2 * a + 1)) _ _ _ _ _ _ _ (by omega) (by omega) h1 ?_
      intro n oa r ob l o k f' st' h4 h5 h6
      refine hQ _ _ _ _ _ _ _ _ _ h4 ?_ (by clear h5 h2; omega)
      rw [h5, h2, exists_from (b := a), or_assoc]
    · refine hQ _ _ _ _ _ _ _ _ _ h1 ?_ (by clear h2; omega)
      rw [h2, exists_from (b := a)]
      have : ¬ ∃ e, a + 1 ≤ e ∧ ∃ b c, e * e + b * b + c * c = m := by
        rintro ⟨e, h1, b, c, h2⟩
        exact none_from (m := m) (by omega) e (b * b + c * c) h1 (by omega)
      simp [this]

/-- The reference program answers every number n in at most
`44 n² + 114 n + 80` steps. -/
theorem reference_spec (n : Nat) :
    ∃ f, (run reference.code f (init n)).status = .halted ∧
      (run reference.code f (init n)).steps ≤ 44 * n * n + 114 * n + 80 ∧
      Correct n (run reference.code f (init n)) := by
  obtain ⟨s, h1, h2⟩ := exists_root n
  have h3 : (s + 1) * (s + 1) ≤ 2 * n + 2 := by
    rw [succ_sq]
    rcases Nat.lt_or_ge s 2 with h | h
    · match s, h with
      | 0, _ => omega
      | 1, _ => omega
    · have := Nat.mul_le_mul_right s h; omega
  have h4 : s + 1 ≤ (s + 1) * (s + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have cost : ((17 * n + 23) * (s + 1) + 5 * n + 12) * (s + 1) + 10 ≤
      44 * n * n + 114 * n + 80 := by
    have e1 := Nat.mul_le_mul_left (17 * n + 23) h3
    have e2 := Nat.mul_le_mul_left (5 * n + 12) (Nat.le_trans h4 h3)
    have e3 : ((17 * n + 23) * (s + 1) + 5 * n + 12) * (s + 1) =
        (17 * n + 23) * ((s + 1) * (s + 1)) + (5 * n + 12) * (s + 1) := by
      rw [Nat.add_assoc, Nat.add_mul, Nat.mul_assoc]
    have e4 : (17 * n + 23) * (2 * n + 2) + (5 * n + 12) * (2 * n + 2) =
        44 * n * n + 114 * n + 70 := by
      rw [← Nat.add_mul, show 17 * n + 23 + (5 * n + 12) = 22 * n + 35 by omega, Nat.mul_add,
        Nat.add_mul, Nat.add_mul, Nat.mul_mul_mul_comm, Nat.mul_assoc 44 n n]
      omega
    omega
  wp_program reference
  refine first_spec h2 (s + 1) 0 n _ _ _ _ _ _ _ (by omega) (by omega) (by omega) ?_
  intro n' oa r ob l o k f st h5 h6 h7
  wp
  refine ⟨by clear h6; simp only; omega, fun t ht _ => flag_answers h5 ?_ (ht 0 _ rfl)⟩
  rw [h6]
  simp [Sum]

end BetterBound.Problems.SumOfThreeSquares
