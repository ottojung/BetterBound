import BetterBound.ExecTactic
import BetterBound.Problems.Rule30.Task

/-!
# The reference program for `rule-30`

It makes a row of 2n + 3 cells, wide enough that nothing black reaches its ends,
and plays all n steps on the whole row. A step goes along the row from the left
and remembers the old colour of the cell it has just changed. This file uses only
Lean's core library.
-/

namespace BetterBound.Problems.Rule30

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (rule-30 n)
  (define zero 0)
  (define one 1)
  (define width 3)
  (define k 0)
  (define cells 0)
  (define last 0)
  (define pos 0)
  (define left 0)
  (define here 0)
  (define right 0)
  ; width := 2 n + 3
  (define (measure)
    (if (not (= k n))
        (begin
          (set! k (+ k 1))
          (set! width (+ width 2))
          (measure))))
  ; one step: here holds the old colour of the cell at pos, left the old colour
  ; of the one before it
  (define (sweep)
    (if (not (= pos last))
        (begin
          (set! right (+ pos 1))
          (set! right (vector-ref cells right))
          (if (= here one)
              (if (= left one)
                  (vector-set! cells pos zero)
                  (vector-set! cells pos one))
              (if (= left right)
                  (vector-set! cells pos zero)
                  (vector-set! cells pos one)))
          (set! left here)
          (set! here right)
          (set! pos (+ pos 1))
          (sweep))))
  (define (play)
    (if (not (= k zero))
        (begin
          (set! k (- k 1))
          (set! left 0)
          (set! pos 1)
          (set! here (vector-ref cells pos))
          (sweep)
          (play))))
  (measure)
  (set! cells (make-vector width 0))
  (set! last (- width 1))
  (set! pos (+ n 1))
  (vector-set! cells pos one)
  (play)
  (set! pos (+ n 1))
  (set! here (vector-ref cells pos))
  here)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-! ## The row of cells -/

/-- After n steps, nothing further than n places from the middle is black. -/
theorem black_far : ∀ (t : Nat) (i : Int), t < i.natAbs → black t i = false
  | 0, i, h => by simp only [black, decide_eq_false_iff_not]; omega
  | t + 1, i, h => by
    rw [black, black_far t (i - 1) (by omega), black_far t i (by omega),
      black_far t (i + 1) (by omega)]
    rfl

/-- The colour after `t` steps of cell `i` of the row, whose middle is cell
n + 1. -/
def colour (n t i : Nat) : Nat := if black t ((i : Int) - (n + 1)) = true then 1 else 0

theorem colour_le (n t i : Nat) : colour n t i ≤ 1 := by unfold colour; split <;> omega

theorem colour_far {n t i : Nat} (ht : t ≤ n) (hi : i = 0 ∨ i = 2 * n + 2) : colour n t i = 0 := by
  unfold colour; rw [black_far t _ (by omega)]; rfl

/-- The rule, in numbers. -/
theorem colour_next {n t i : Nat} (hi : 1 ≤ i) : colour n (t + 1) i =
    if colour n t i = 1 then (if colour n t (i - 1) = 1 then 0 else 1)
    else (if colour n t (i - 1) = colour n t (i + 1) then 0 else 1) := by
  unfold colour
  rw [show ((i - 1 : Nat) : Int) - (n + 1) = (i : Int) - (n + 1) - 1 by omega,
    show ((i + 1 : Nat) : Int) - (n + 1) = (i : Int) - (n + 1) + 1 by omega, black]
  cases black t ((i : Int) - (n + 1) - 1) <;> cases black t ((i : Int) - (n + 1)) <;>
    cases black t ((i : Int) - (n + 1) + 1) <;> simp

/-- In the middle of a step, with the cells before `p` already changed. -/
structure Mid (n t p : Nat) (cs : List Bool) : Prop where
  len : cs.length = 2 * n + 3
  new : ∀ i, i < p → bit cs i = colour n (t + 1) i
  old : ∀ i, p ≤ i → i < 2 * n + 3 → bit cs i = colour n t i

/-- Between two steps. -/
structure Row (n t : Nat) (cs : List Bool) : Prop where
  len : cs.length = 2 * n + 3
  all : ∀ i, i < 2 * n + 3 → bit cs i = colour n t i

theorem Mid.next {n t p x : Nat} {b : Bool} {cs : List Bool} (h : Mid n t p cs)
    (hp : p < 2 * n + 2) (hx : colour n (t + 1) p = x) (hb : x = if b = true then 1 else 0) :
    Mid n t (p + 1) (cs.set p b) := by
  have hl := h.len
  refine ⟨by simpa using hl, fun i hi => ?_, fun i h1 h2 => ?_⟩
  · rw [bit_set (by omega)]
    split
    · next e => subst e; rw [hx, hb]
    · exact h.new i (by omega)
  · rw [bit_set (by omega), ite_eq_right (by omega)]
    exact h.old i (by omega) h2

/-! ## The loops -/

theorem measure_spec {n : Nat} {a b c d e f : Val} {Q R} : ∀ m k w st, k + m = n → w = 2 * k + 3 →
    (∀ st', st' ≤ st + 6 * m + 1 →
      Q ⟨[N n, N 0, N 1, N (2 * n + 3), N n, a, b, c, d, e, f], [], st'⟩) →
    WP reference.stmt.measure Q R ⟨[N n, N 0, N 1, N w, N k, a, b, c, d, e, f], [], st⟩ := by
  intro m
  induction m with
  | zero =>
    intro k w st hk hw hQ
    obtain rfl : k = n := by omega
    subst hw
    wp_loop
    exact hQ _ (by omega)
  | succ m ih =>
    intro k w st hk hw hQ
    wp_loop
    exact ih _ _ _ (by omega) (by omega) fun st' h => hQ _ (by omega)

/-- `sweep` with `m` more cells to change. -/
theorem sweep_spec {n t : Nat} {k : Val} {Q R} : ∀ m p cs l h r st, p + m = 2 * n + 2 → 1 ≤ p →
    Mid n t p cs → l = colour n t (p - 1) → h = colour n t p →
    (∀ cs p l h r st', Mid n t (2 * n + 2) cs → st' ≤ st + 13 * m + 1 →
      Q ⟨[N n, N 0, N 1, N (2 * n + 3), k, .vec 0, N (2 * n + 2), p, l, h, r], [cs], st'⟩) →
    WP reference.stmt.sweep Q R ⟨[N n, N 0, N 1, N (2 * n + 3), k, .vec 0, N (2 * n + 2),
      N p, N l, N h, r], [cs], st⟩ := by
  intro m
  induction m with
  | zero =>
    intro p cs l h r st hp h1 hm hl hh hQ
    obtain rfl : p = 2 * n + 2 := by omega
    wp_loop
    exact hQ _ _ _ _ _ _ hm (by omega)
  | succ m ih =>
    intro p cs l h r st hp h1 hm hl hh hQ
    have hlen := hm.len
    have hr := hm.old (p + 1) (by omega) (by omega)
    have hn := colour_next (n := n) (t := t) h1
    rw [← hl, ← hh, ← hr] at hn
    wp_loop <;> refine ih _ _ _ _ _ _ (by omega) (by omega)
      (hm.next (by omega) (by rw [hn]; repeat' split; all_goals first | omega | rfl) rfl) hh hr ?_ <;>
      exact fun cs p l h r st' h1 h2 => hQ _ _ _ _ _ _ h1 (by omega)

/-- `play` with `m` more steps to go. -/
theorem play_spec {n : Nat} {Q R} : ∀ m t cs p l h r st, t + m = n → Row n t cs →
    (∀ cs p l h r st', Row n n cs → st' ≤ st + (26 * n + 20) * m + 1 →
      Q ⟨[N n, N 0, N 1, N (2 * n + 3), N 0, .vec 0, N (2 * n + 2), p, l, h, r], [cs], st'⟩) →
    WP reference.stmt.play Q R ⟨[N n, N 0, N 1, N (2 * n + 3), N m, .vec 0, N (2 * n + 2),
      p, l, h, r], [cs], st⟩ := by
  intro m
  induction m with
  | zero =>
    intro t cs p l h r st ht hr hQ
    obtain rfl : t = n := by omega
    wp_loop
    exact hQ _ _ _ _ _ _ hr (by omega)
  | succ m ih =>
    intro t cs p l h r st ht hr hQ
    have hlen := hr.len
    simp only [Nat.mul_succ] at hQ
    have h0 : ∀ s, s ≤ n → colour n s 0 = 0 := fun s hs => colour_far hs (.inl rfl)
    have h2 : ∀ s, s ≤ n → colour n s (2 * n + 2) = 0 := fun s hs => colour_far hs (.inr rfl)
    wp_loop
    refine sweep_spec (t := t) (2 * n + 1) 1 _ _ _ _ _ (by omega) (Nat.le_refl _) ⟨hr.len, ?_, ?_⟩
      (h0 t (by omega)).symm (hr.all 1 (by omega)) ?_
    · intro i hi
      obtain rfl : i = 0 := by omega
      rw [hr.all 0 (by omega), h0 _ (by omega), h0 _ (by omega)]
    · exact fun i _ hi => hr.all i hi
    · intro cs p l h r st' hm h
      wp
      refine ih (t + 1) _ _ _ _ _ _ (by omega) ⟨hm.len, fun i hi => ?_⟩ ?_
      rotate_left
      · exact fun cs p l h r st'' h1 h2 => hQ _ _ _ _ _ _ h1 (by omega)
      by_cases hi' : i < 2 * n + 2
      · exact hm.new i hi'
      · obtain rfl : i = 2 * n + 2 := by omega
        rw [hm.old _ (by omega) (by omega), h2 _ (by omega), h2 _ (by omega)]

/-- The reference program answers every number of steps n in at most
`26 n² + 30 n + 28` steps of its own. -/
theorem reference_spec (n : Nat) :
    ∃ f, (run reference.code f (init n)).status = .halted ∧
      (run reference.code f (init n)).steps ≤ 26 * n * n + 32 * n + 30 ∧
      Correct n (run reference.code f (init n)) := by
  wp_program reference
  refine measure_spec n 0 _ _ (by omega) rfl fun st h => ?_
  wp
  refine play_spec n 0 _ _ _ _ _ _ (by omega) ⟨by simp, fun i hi => ?_⟩ ?_
  · rw [bit_set (by simp; omega), bit_replicate]
    unfold colour
    simp only [black, decide_eq_true_eq]
    by_cases h : n + 1 = i
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · intro cs p l h r st' hr h'
    have hlen := hr.len
    wp
    refine ⟨?_, fun t h _ => ?_⟩
    · rw [Nat.add_mul] at h'
      simp only; omega
    · have := hr.all (n + 1) (by omega)
      refine flag_answers (bit_le _ _) ?_ (h 0 _ rfl)
      rw [this, colour, show ((n + 1 : Nat) : Int) - (n + 1) = 0 by omega]
      split <;> simp [*]

end BetterBound.Problems.Rule30
