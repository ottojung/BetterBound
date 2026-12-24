import BetterBound.ExecTactic
import BetterBound.Problems.BalancedBrackets.Task

/-!
# The reference program for `balanced-brackets`

It goes along the row and counts how many brackets are open. A closing bracket
when none is open spoils the row, and so does an open one at the end. It always
reads the whole row. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.BalancedBrackets

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (balanced-brackets row)
  (define n (vector-length row))
  (define pos 0)
  (define bracket 0)
  (define open 0)
  (define zero 0)
  (define one 1)
  (define good 1)
  (define (scan)
    (if (not (= pos n))
        (begin
          (set! bracket (vector-ref row pos))
          (if (= bracket one)
              (set! open (+ open 1))
              (if (= open zero)
                  (set! good 0)
                  (set! open (- open 1))))
          (set! pos (+ pos 1))
          (scan))))
  (scan)
  (if (not (= open zero))
      (set! good 0))
  good)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-! ## Counting open brackets -/

/-- With `d` brackets open, `x` closes them all, and never closes one that is not
open. -/
def closes : Nat → List Bool → Bool
  | d, [] => d == 0
  | d, true :: x => closes (d + 1) x
  | 0, false :: _ => false
  | d + 1, false :: x => closes d x

/-- A balanced row changes nothing about what the brackets after it must do. -/
theorem closes_append {a : List Bool} (h : Balanced a) : ∀ d x, closes d (a ++ x) = closes d x := by
  induction h with
  | empty => exact fun _ _ => rfl
  | pair a b _ _ iha ihb =>
    intro d x
    have : true :: a ++ false :: b ++ x = true :: (a ++ (false :: (b ++ x))) := by simp
    rw [this, closes, iha, closes, ihb]

/-- With one bracket more open, `x` is a balanced row, the bracket that closes
it, and a rest that closes the others. -/
theorem split_of_closes : ∀ (n : Nat) (x : List Bool), x.length ≤ n → ∀ d, closes (d + 1) x = true →
    ∃ a b, x = a ++ false :: b ∧ Balanced a ∧ closes d b = true := by
  intro n
  induction n with
  | zero =>
    intro x hx d h
    match x with
    | [] => simp [closes] at h
  | succ n ih =>
    intro x hx d h
    match x with
    | [] => simp [closes] at h
    | false :: x => exact ⟨[], x, rfl, .empty, h⟩
    | true :: x =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hx
      obtain ⟨a, b, rfl, ha, hb⟩ := ih x hx (d + 1) h
      obtain ⟨a', b', rfl, ha', hb'⟩ := ih b (by simp at hx; omega) d hb
      exact ⟨true :: a ++ false :: a', b', by simp, .pair a a' ha ha', hb'⟩

theorem closes_iff (x : List Bool) : closes 0 x = true ↔ Balanced x := by
  constructor
  · intro h
    have : ∀ (n : Nat) (x : List Bool), x.length ≤ n → closes 0 x = true → Balanced x := by
      intro n
      induction n with
      | zero =>
        intro x hx _
        match x with
        | [] => exact .empty
      | succ n ih =>
        intro x hx h
        match x with
        | [] => exact .empty
        | true :: x =>
          obtain ⟨a, b, rfl, ha, hb⟩ := split_of_closes _ x (Nat.le_refl _) 0 h
          exact .pair a b ha (ih b (by simp at hx; omega) hb)
    exact this _ x (Nat.le_refl _) h
  · intro h
    have := closes_append h 0 []
    simpa [closes] using this

/-! ## The loop -/

/-- `scan` with the brackets `y` still to come and `d` open. -/
theorem scan_spec {x : List Bool} {Q R} : ∀ (y : List Bool) i b d g st,
    x.drop i = y → i + y.length = x.length → g ≤ 1 →
    (∀ i b d' g' st', g' ≤ 1 → ((g' = 1 ∧ d' = 0) ↔ (g = 1 ∧ closes d y = true)) →
      st' ≤ st + 9 * y.length + 1 →
      Q ⟨[.vec 0, N x.length, i, b, N d', N 0, N 1, N g'], [x], st'⟩) →
    WP reference.stmt.scan Q R ⟨[.vec 0, N x.length, N i, b, N d, N 0, N 1, N g], [x], st⟩ := by
  intro y
  induction y with
  | nil =>
    intro i b d g st hy hi hg hQ
    simp only [List.length_nil] at hi hQ
    wp_loop
    exact hQ _ _ _ _ _ hg (by simp [closes]) (by omega)
  | cons c y ih =>
    intro i b d g st hy hi hg hQ
    obtain ⟨hb, hy', hi'⟩ := drop_cons hy
    simp only [List.length_cons] at hi hQ
    cases c with
    | true =>
      simp only [ite_true] at hb
      wp_loop
      refine ih _ _ _ _ _ hy' (by omega) hg fun i b d' g' st' h1 h2 h3 => ?_
      exact hQ _ _ _ _ _ h1 (by rw [h2]; rfl) (by omega)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hb
      match d with
      | 0 =>
        wp_loop
        refine ih _ _ _ _ _ hy' (by omega) (by omega) fun i b d' g' st' h1 h2 h3 => ?_
        exact hQ _ _ _ _ _ h1 (by rw [h2]; simp [closes]) (by omega)
      | d + 1 =>
        wp_loop
        refine ih _ _ _ _ _ hy' (by omega) hg fun i b d' g' st' h1 h2 h3 => ?_
        exact hQ _ _ _ _ _ h1 (by rw [h2]; rfl) (by omega)

/-- The reference program answers every row of n brackets in at most `9 n + 13`
steps. -/
theorem reference_spec (x : List Bool) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 9 * x.length + 13 ∧
      Correct x (run reference.code f (init x)) := by
  wp_program reference
  refine scan_spec x 0 _ _ _ _ rfl (by omega) (by omega) fun i b d g st h1 h2 h3 => ?_
  rw [closes_iff] at h2
  wp <;> refine ⟨by simp only; omega, fun t h _ => ?_⟩
  · exact flag_answers (by omega) (by rw [← (by simpa using h2 : _ ↔ Balanced x)]; omega) (h 0 _ rfl)
  · exact flag_answers h1 (by rw [← (by simpa using h2 : _ ↔ Balanced x)]; omega) (h 0 _ rfl)

end BetterBound.Problems.BalancedBrackets
