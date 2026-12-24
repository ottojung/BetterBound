import BetterBound.ExecTactic
import BetterBound.Problems.BestTrade.Task

/-!
# The reference program for `best-trade`

It tries every day to buy on, and for each one follows the price to the end of
the row, keeping the best gain so far. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.BestTrade

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (best-trade days)
  (define n (vector-length days))
  (define buy 0)
  (define day 0)
  (define up 0)
  (define one 1)
  (define gain 0)
  (define best 0)
  ; follow the price from this day to the end. The gain changes by 1 a day, so
  ; it can only beat the best one by going up from exactly there
  (define (follow)
    (if (not (= day n))
        (begin
          (set! up (vector-ref days day))
          (if (= up one)
              (begin
                (if (= gain best)
                    (set! best (+ best 1)))
                (set! gain (+ gain 1)))
              (set! gain (- gain 1)))
          (set! day (+ day 1))
          (follow))))
  ; try every day to buy on
  (define (try)
    (if (not (= buy n))
        (begin
          (set! day buy)
          (set! gain 0)
          (follow)
          (set! buy (+ buy 1))
          (try))))
  (try)
  best)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

theorem change_append (a b : List Bool) : change (a ++ b) = change a + change b := by
  induction a with
  | nil => simp [change]
  | cons c a ih => simp only [List.cons_append, change, ih]; omega

/-- `m` is the best of `m₀` and `g` plus the change over the first days of `y`. -/
structure Best (m₀ : Nat) (g : Int) (y : List Bool) (m : Nat) : Prop where
  old : m₀ ≤ m
  all : ∀ b c, y = b ++ c → g + change b ≤ m
  made : m = m₀ ∨ ∃ b c, y = b ++ c ∧ g + change b = m

theorem Best.cons {m₀ m₁ m : Nat} {g : Int} {up : Bool} {y : List Bool}
    (h : Best m₁ (g + if up then 1 else -1) y m) (hg : g ≤ m₀)
    (h₁ : m₁ = m₀ ∨ (m₁ : Int) = g + if up then 1 else -1) (h0 : m₀ ≤ m₁) :
    Best m₀ g (up :: y) m := by
  refine ⟨Nat.le_trans h0 h.old, ?_, ?_⟩
  · intro b c hb
    have := h.old
    match b with
    | [] => simp only [change]; omega
    | u :: b =>
      simp only [List.cons_append, List.cons.injEq] at hb
      obtain ⟨rfl, hb⟩ := hb
      have := h.all b c hb
      simp only [change]; omega
  · rcases h.made with h' | ⟨b, c, hb, h'⟩
    · rcases h₁ with h₁ | h₁
      · exact .inl (h'.trans h₁)
      · exact .inr ⟨[up], y, rfl, by simp only [change]; omega⟩
    · exact .inr ⟨up :: b, c, by rw [hb]; rfl, by simp only [change]; omega⟩

/-- `follow` with the days `y` still to come. -/
theorem follow_spec {x : List Bool} {buy : Val} {Q R} :
    ∀ (y : List Bool) i u (g : Int) (m₀ : Nat) st,
    x.drop i = y → i + y.length = x.length → g ≤ m₀ →
    (∀ i u g' m st', Best m₀ g y m → st' ≤ st + 10 * y.length + 1 →
      Q ⟨[.vec 0, N x.length, buy, i, u, N 1, g', N m], [x], st'⟩) →
    WP reference.stmt.follow Q R
      ⟨[.vec 0, N x.length, buy, N i, u, N 1, .num g, N m₀], [x], st⟩ := by
  intro y
  induction y with
  | nil =>
    intro i u g m₀ st hy hi hg hQ
    simp only [List.length_nil] at hi hQ
    wp_loop
    refine hQ _ _ _ _ _ ⟨Nat.le_refl _, ?_, .inl rfl⟩ (by omega)
    intro b c hb
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hb.symm
    simp only [change]; omega
  | cons c y ih =>
    intro i u g m₀ st hy hi hg hQ
    obtain ⟨hb, hy', hi'⟩ := drop_cons hy
    simp only [List.length_cons] at hi hQ
    cases c with
    | true =>
      simp only [ite_true] at hb
      wp_loop <;> refine ih _ _ _ _ _ hy' (by omega) (by omega) fun i u g' m st' h1 h2 => ?_ <;>
        exact hQ _ _ _ _ _ (h1.cons hg (by first | exact .inl rfl | (simp only [ite_true]; omega))
          (by omega)) (by omega)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hb
      wp_loop
      refine ih _ _ _ _ _ hy' (by omega) (by omega) fun i u g' m st' h1 h2 => ?_
      exact hQ _ _ _ _ _ (h1.cons hg (.inl rfl) (by omega)) (by omega)

/-- `m` is the best of `m₀` and the change over any days in a row in `y`. -/
structure BestOf (m₀ : Nat) (y : List Bool) (m : Nat) : Prop where
  old : m₀ ≤ m
  all : ∀ a b c, y = a ++ b ++ c → change b ≤ m
  made : m = m₀ ∨ ∃ a b c, y = a ++ b ++ c ∧ change b = m

/-- `try` with the days `y` still to try. The bound on the steps is stated twice
over, because all the trades together are half of the square. -/
theorem try_spec {x : List Bool} {Q R} : ∀ (y : List Bool) i d u g (m₀ : Nat) st,
    x.drop i = y → i + y.length = x.length →
    (∀ i d u g m st', BestOf m₀ y m →
      2 * st' ≤ 2 * st + (10 * y.length + 22) * y.length + 2 →
      Q ⟨[.vec 0, N x.length, i, d, u, N 1, g, N m], [x], st'⟩) →
    WP reference.stmt.try Q R
      ⟨[.vec 0, N x.length, N i, d, u, N 1, g, N m₀], [x], st⟩ := by
  intro y
  induction y with
  | nil =>
    intro i d u g m₀ st hy hi hQ
    simp only [List.length_nil] at hi hQ
    wp_loop
    refine hQ _ _ _ _ _ _ ⟨Nat.le_refl _, ?_, .inl rfl⟩ (by omega)
    intro a b c hb
    obtain ⟨h, -⟩ := List.append_eq_nil_iff.mp hb.symm
    obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp h
    simp only [change]; omega
  | cons c y ih =>
    intro i d u g m₀ st hy hi hQ
    obtain ⟨-, hy', hi'⟩ := drop_cons hy
    have hsq : (10 * (y.length + 1) + 22) * (y.length + 1) =
        (10 * y.length + 22) * y.length + 20 * y.length + 32 := by
      simp only [Nat.mul_add, Nat.add_mul]; omega
    simp only [List.length_cons] at hi hQ
    rw [hsq] at hQ
    wp_loop
    refine follow_spec _ _ _ _ _ _ hy (by simp only [List.length_cons]; omega) (by omega) ?_
    intro j u g m₁ st' h1 h2
    simp only [List.length_cons] at h2
    wp
    refine ih _ _ _ _ _ _ hy' (by omega) fun i d u g m st'' h3 h4 => ?_
    refine hQ _ _ _ _ _ _ ⟨Nat.le_trans h1.old h3.old, ?_, ?_⟩ (by omega)
    · intro a b c' hb
      match a with
      | [] =>
        have := h1.all b c' (by simpa using hb)
        have := h3.old
        omega
      | a₀ :: a =>
        simp only [List.cons_append, List.cons.injEq] at hb
        exact h3.all a b c' hb.2
    · rcases h3.made with h | ⟨a, b, c', hb, h⟩
      · rcases h1.made with h' | ⟨b, c', hb, h'⟩
        · exact .inl (h.trans h')
        · exact .inr ⟨[], b, c', by simpa using hb, by omega⟩
      · exact .inr ⟨c :: a, b, c', by rw [hb]; simp, h⟩

/-- The reference program answers every row of n days in at most
`5 n² + 11 n + 10` steps. -/
theorem reference_spec (x : List Bool) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 5 * x.length * x.length + 11 * x.length + 10 ∧
      Correct x (run reference.code f (init x)) := by
  wp_program reference
  refine try_spec x 0 _ _ _ _ _ rfl (by omega) fun i d u g m st h1 h2 => ?_
  have e : (10 * x.length + 22) * x.length = 2 * (5 * x.length * x.length) + 22 * x.length := by
    rw [Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
  wp
  refine ⟨by simp only; omega, fun t h _ => ⟨m, ?_, h1.all, h 0 _ rfl⟩⟩
  rcases h1.made with h | h
  · exact ⟨[], [], x, rfl, by rw [h]; rfl⟩
  · exact h

end BetterBound.Problems.BestTrade
