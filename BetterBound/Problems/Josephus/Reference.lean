import BetterBound.ExecTactic
import BetterBound.Problems.Josephus.Task

/-!
# The reference program for `josephus`

In a circle of one, the last person is at place 0. When a person steps out of a
circle of k people and the count goes on, the places shift by 2. So the last
person's place in a circle of k people is 2 more than in a circle of k − 1,
counted round the circle. The program works its way up from 1 person to n with
this rule. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Josephus

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (josephus n)
  (define people 1)
  (define place 0)
  ; place is where the last person stands in a circle of this many people
  (define (grow)
    (if (not (= people n))
        (begin
          (set! people (+ people 1))
          (set! place (+ place 2))
          (if (= place people)
              (set! place 0))
          (grow))))
  (grow)
  (set! place (+ place 1))
  place)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-- The place of the last person in a circle of n + 1 people, counted from 0. -/
def place : Nat → Nat
  | 0 => 0
  | n + 1 => if place n + 2 = n + 2 then 0 else place n + 2

theorem place_le (n : Nat) : place n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => unfold place; split <;> omega

theorem last_eq : ∀ (n : Nat) (l : List Nat), l.length = n + 1 → l[place n]? = some (last l) := by
  intro n
  induction n with
  | zero =>
    intro l hl
    match l, hl with
    | [a], _ => simp [place, last]
  | succ n ih =>
    intro l hl
    match l, hl with
    | a :: b :: rest, hl =>
      have hr : rest.length = n := by simpa using hl
      have h := ih (rest ++ [a]) (by simp [hr])
      rw [last, ← h, place]
      have := place_le n
      split
      · next e => simp [show place n = rest.length by omega]
      · next e =>
        rw [List.getElem?_append_left (by omega)]
        simp

/-- `grow` from a circle of `i + 1` people, with `k` more people to come. -/
theorem grow_spec {n : Nat} {Q R} : ∀ k i p st, n = i + k + 1 → p = place i →
    (∀ st', st' ≤ st + 8 * k + 1 → Q ⟨[N n, N n, N (place (n - 1))], [], st'⟩) →
    WP reference.stmt.grow Q R ⟨[N n, N (i + 1), N p], [], st⟩ := by
  intro k
  induction k with
  | zero =>
    intro i p st hn hp hQ
    obtain rfl : i = n - 1 := by omega
    wp_loop
    subst hp
    wp_exact hQ _ (Nat.le_refl _)
  | succ k ih =>
    intro i p st hn hp hQ
    have hp' : place (i + 1) = if place i + 2 = i + 2 then 0 else place i + 2 := rfl
    rw [← hp] at hp'
    wp_loop <;> refine ih _ _ _ (by omega) (by rw [hp']; split <;> omega)
      fun st' h => hQ _ (by omega)

/-- The reference program answers every circle of x + 1 people in at most
`8 x + 6` steps. -/
theorem reference_spec (x : Nat) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 8 * x + 6 ∧
      Correct x (run reference.code f (init x)) := by
  wp_program reference
  refine grow_spec x 0 _ _ (by omega) rfl fun st h => ?_
  wp
  refine ⟨by simp only; omega, fun t h _ => ?_⟩
  have hl := last_eq x (List.range' 1 (x + 1)) (by simp)
  rw [List.getElem?_range' (by have := place_le x; omega)] at hl
  rw [Correct, h 0 _ rfl, ← Option.some.inj hl]
  simp [N]; omega

end BetterBound.Problems.Josephus
