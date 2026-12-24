import BetterBound.ExecTactic
import BetterBound.Problems.TakeAway.Task

/-!
# The reference program for `take-away`

It works out who wins with 1 stone, 2 stones, 3 stones and so on up to the
number it was given. A pile is winning if taking 1, 3 or 4 stones can leave a
losing pile, so it only needs the last four results. This file uses only Lean's
core library.
-/

namespace BetterBound.Problems.TakeAway

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (take-away n)
  (define zero 0)
  ; whether the player to move wins with a pile this big, and with 1, 2 and 3
  ; stones fewer. Fewer than no stones counts as 1: nobody can leave that pile
  (define now 0)
  (define one-less 1)
  (define two-less 1)
  (define three-less 1)
  (define next 0)
  (define (grow)
    (if (not (= n zero))
        (begin
          (set! next 0)
          (if (= now zero)
              (set! next 1))
          (if (= two-less zero)
              (set! next 1))
          (if (= three-less zero)
              (set! next 1))
          (set! three-less two-less)
          (set! two-less one-less)
          (set! one-less now)
          (set! now next)
          (set! n (- n 1))
          (grow))))
  (grow)
  now)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

/-- `result (n + 3)` is 1 if the player to move wins with n stones and 0 if not.
The three results before that stand for piles of fewer than no stones. -/
def result : Nat → Nat
  | 0 | 1 | 2 => 1
  | 3 => 0
  | n + 4 => if result (n + 3) = 0 ∨ result (n + 1) = 0 ∨ result n = 0 then 1 else 0

theorem result_le : ∀ n, result n ≤ 1
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => by unfold result; split <;> omega

/-- `result` follows the rules of the game. -/
theorem result_spec : ∀ n, (result (n + 3) = 1 → Wins n) ∧ (result (n + 3) = 0 → Loses n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨fun h => absurd h (by decide), fun _ => .stuck 0 (by
        rintro m (rfl | rfl | rfl) h <;> omega)⟩
    | n + 1 =>
      -- what a move of `m` leaves
      have left : ∀ m, Allowed m → m ≤ n + 1 → n + 1 - m < n + 1 := by
        rintro m (rfl | rfl | rfl) h <;> omega
      have e : result (n + 1 + 3) =
        if result (n + 3) = 0 ∨ result (n + 1) = 0 ∨ result n = 0 then 1 else 0 := rfl
      rw [e]
      -- a result of 0 belongs to a pile with 0 or more stones
      have low : ∀ k, result k = 0 → 3 ≤ k := by
        intro k hk
        match k with
        | 0 | 1 | 2 => exact absurd hk (by decide)
        | k + 3 => omega
      constructor
      · intro h
        have h : result (n + 3) = 0 ∨ result (n + 1) = 0 ∨ result n = 0 := by
          split at h
          · assumption
          · omega
        rcases h with h | h | h
        · exact .move _ 1 (.inl rfl) (by omega) ((ih n (by omega)).2 h)
        · have := low _ h
          refine .move _ 3 (.inr (.inl rfl)) (by omega) ((ih (n + 1 - 3) (by omega)).2 ?_)
          rwa [show n + 1 - 3 + 3 = n + 1 by omega]
        · have := low _ h
          refine .move _ 4 (.inr (.inr rfl)) (by omega) ((ih (n + 1 - 4) (by omega)).2 ?_)
          rwa [show n + 1 - 4 + 3 = n by omega]
      · intro h
        have h : ¬ (result (n + 3) = 0 ∨ result (n + 1) = 0 ∨ result n = 0) := by
          split at h
          · omega
          · assumption
        have h1 := result_le (n + 3)
        have h2 := result_le (n + 1)
        have h3 := result_le n
        refine .stuck _ ?_
        rintro m (rfl | rfl | rfl) hm
        · exact (ih n (by omega)).1 (by omega)
        · refine (ih (n + 1 - 3) (by omega)).1 ?_
          rw [show n + 1 - 3 + 3 = n + 1 by omega]; omega
        · refine (ih (n + 1 - 4) (by omega)).1 ?_
          rw [show n + 1 - 4 + 3 = n by omega]; omega

/-- No pile is both winning and losing. -/
theorem not_both : ∀ n, Wins n → ¬ Loses n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨_, m, ha, hm, hl⟩ ⟨_, hw⟩
    exact ih (n - m) (by rcases ha with rfl | rfl | rfl <;> omega) (hw m ha hm) hl

theorem result_iff (n : Nat) : result (n + 3) = 1 ↔ Wins n := by
  refine ⟨(result_spec n).1, fun h => ?_⟩
  have h1 := result_le (n + 3)
  have : result (n + 3) ≠ 0 := fun h0 => not_both n h ((result_spec n).2 h0)
  omega

/-- `grow` with `k` more stones to add. -/
theorem grow_spec {Q R} : ∀ k i x st,
    (∀ b c d x st', st' ≤ st + 14 * k + 1 → Q ⟨[N 0, N 0, N (result (i + k + 3)), b, c, d, x], [], st'⟩) →
    WP reference.stmt.grow Q R ⟨[N k, N 0, N (result (i + 3)), N (result (i + 2)),
      N (result (i + 1)), N (result i), x], [], st⟩ := by
  intro k
  induction k with
  | zero => intro i x st hQ; wp_loop; exact hQ _ _ _ _ _ (by omega)
  | succ k ih =>
    intro i x st hQ
    have e : result (i + 1 + 3) =
      if result (i + 3) = 0 ∨ result (i + 1) = 0 ∨ result i = 0 then 1 else 0 := rfl
    have key : ∀ x st', st' ≤ st + 14 → WP reference.stmt.grow Q R
        ⟨[N k, N 0, N (result (i + 1 + 3)), N (result (i + 1 + 2)),
          N (result (i + 1 + 1)), N (result (i + 1)), x], [], st'⟩ := by
      intro x st' h
      refine ih (i + 1) x st' fun b c d x st'' h' => ?_
      wp_exact hQ b c d x st'' (by omega)
    wp_loop <;> simp only [*, true_or, or_true, ite_true, or_self, ite_false] at e <;>
      rw [e] at key <;> exact key _ _ (by omega)

/-- The reference program answers every pile of n stones in at most `14 n + 9`
steps. -/
theorem reference_spec (n : Nat) :
    ∃ f, (run reference.code f (init n)).status = .halted ∧
      (run reference.code f (init n)).steps ≤ 14 * n + 9 ∧
      Correct n (run reference.code f (init n)) := by
  wp_program reference
  refine grow_spec n 0 _ _ fun b c d x st h => ?_
  wp
  refine ⟨by simp only; omega, fun t h _ => ?_⟩
  exact flag_answers (result_le _) (by rw [Nat.zero_add, result_iff]) (h 0 _ rfl)

end BetterBound.Problems.TakeAway
