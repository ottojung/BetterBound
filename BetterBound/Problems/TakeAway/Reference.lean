import BetterBound.Reader
import BetterBound.Problems.Counting
import BetterBound.Problems.TakeAway.Task

/-!
# The reference program for `take-away`

It works out who wins with 1 stone, 2 stones, 3 stones and so on up to the number it was
given. A pile is winning if taking 1, 3 or 4 stones can leave a losing pile, so it only needs
the last four results. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.TakeAway

/-- The reference program. -/
def reference : Program := scheme! "
; whether one of the piles that a move can leave is losing
(define (can-win? take-1 take-3 take-4)
  (if take-1
      (if take-3
          (if take-4 #f #t)
          #t)
      #t))

; now says if a pile is winning, and the others say it of piles with 1, 2 and 3 stones
; fewer. A pile of fewer than no stones counts as winning, because no move leaves it.
(define (grow left now one-less two-less three-less)
  (if (= left 0)
      now
      (grow (- left 1) (can-win? now two-less three-less) now one-less two-less)))

(define (take-away n)
  (grow n #f #t #t #t))"

/-- `result (n + 3)` says if the player to move wins with n stones. The three results before
that stand for piles of fewer than no stones. -/
def result : Nat → Bool
  | 0 | 1 | 2 => true
  | 3 => false
  | n + 4 => !(result (n + 3) && result (n + 1) && result n)

/-- `result` follows the rules of the game. -/
theorem result_spec : ∀ n,
    (result (n + 3) = true → Wins n) ∧ (result (n + 3) = false → Loses n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨fun h => absurd h (by decide), fun _ => .stuck 0 (by
        rintro m (rfl | rfl | rfl) h <;> omega)⟩
    | n + 1 =>
      have e : result (n + 1 + 3) = !(result (n + 3) && result (n + 1) && result n) := rfl
      rw [e]
      -- only a pile with 0 or more stones is losing
      have low : ∀ k, result k = false → 3 ≤ k := by
        intro k hk
        match k with
        | 0 | 1 | 2 => exact absurd hk (by decide)
        | k + 3 => omega
      constructor
      · intro h
        have h : result (n + 3) = false ∨ result (n + 1) = false ∨ result n = false := by
          revert h; cases result (n + 3) <;> cases result (n + 1) <;> cases result n <;> simp
        rcases h with h | h | h
        · exact .move _ 1 (.inl rfl) (by omega) ((ih n (by omega)).2 h)
        · have := low _ h
          refine .move _ 3 (.inr (.inl rfl)) (by omega) ((ih (n + 1 - 3) (by omega)).2 ?_)
          rwa [show n + 1 - 3 + 3 = n + 1 by omega]
        · have := low _ h
          refine .move _ 4 (.inr (.inr rfl)) (by omega) ((ih (n + 1 - 4) (by omega)).2 ?_)
          rwa [show n + 1 - 4 + 3 = n by omega]
      · intro h
        simp only [Bool.not_eq_false', Bool.and_eq_true] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        refine .stuck _ ?_
        rintro m (rfl | rfl | rfl) hm
        · exact (ih n (by omega)).1 h1
        · refine (ih (n + 1 - 3) (by omega)).1 ?_
          rwa [show n + 1 - 3 + 3 = n + 1 by omega]
        · refine (ih (n + 1 - 4) (by omega)).1 ?_
          rwa [show n + 1 - 4 + 3 = n by omega]

/-- No pile is both winning and losing. -/
theorem not_both : ∀ n, Wins n → ¬ Loses n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨_, m, ha, hm, hl⟩ ⟨_, hw⟩
    exact ih (n - m) (by rcases ha with rfl | rfl | rfl <;> omega) (hw m ha hm) hl

theorem result_iff (n : Nat) : result (n + 3) = true ↔ Wins n := by
  refine ⟨(result_spec n).1, fun h => ?_⟩
  cases h0 : result (n + 3) with
  | true => rfl
  | false => exact absurd ((result_spec n).2 h0) (not_both n h)

theorem canWin_spec (a b c : Bool) (t : Nat) :
    Calls reference 0 [.bool a, .bool b, .bool c] ⟨[], t⟩ fun v s =>
      v = .bool (!(a && b && c)) ∧ s.heap = [] ∧ s.steps ≤ t + 6 := by
  enter
  cases a <;> cases b <;> cases c <;> simp

/-- `grow` from a pile of `i` stones, with `k` more to add. -/
theorem grow_spec (k : Nat) : ∀ i t,
    Calls reference 1 [.int k, .bool (result (i + 3)), .bool (result (i + 2)),
      .bool (result (i + 1)), .bool (result i)] ⟨[], t⟩ fun v s =>
        v = .bool (result (i + k + 3)) ∧ s.steps ≤ t + 20 * k + logs k + 5 := by
  induction k with
  | zero => intro i t; enter; simp
  | succ k ih =>
    intro i t
    have h1 : longest (k + 1 : Nat) 1 k ≤ (k + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h2 : logs (k + 1) = logs k + (k + 1).log2 := rfl
    enter
    refine (canWin_spec _ _ _ _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, hs⟩
    step
    exact (ih (i + 1) _).mono fun v s ⟨h3, h4⟩ =>
      ⟨by rw [h3, show i + 1 + k + 3 = i + (k + 4) by omega], by simp only at hs; omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : reference.Answers (args n) fun d k =>
    Correct n d ∧ k ≤ 20 * n + logs n + 6 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  exact (grow_spec n 0 _).mono fun v s ⟨h1, h2⟩ =>
    ⟨.bool _, h1, Data.says_bool (by rw [Nat.zero_add]; exact result_iff n), by omega⟩

end BetterBound.Problems.TakeAway
