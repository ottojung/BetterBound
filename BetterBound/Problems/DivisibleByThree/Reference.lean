import BetterBound.Reader
import BetterBound.Problems.Counting
import BetterBound.Problems.DivisibleByThree.Task

/-!
# The reference program for `divisible-by-three`

It takes 3 away until the number is 0, 1 or 2, as a child counts. This file uses only Lean's
core library.
-/

namespace BetterBound.Problems.DivisibleByThree

/-- The reference program. -/
def reference : Program := scheme! "
(define (divisible-by-three n)
  (if (< n 3)
      (= n 0)
      (divisible-by-three (- n 3))))"

theorem count_spec (n : Nat) : ∀ t, Calls reference 0 [.int n] ⟨[], t⟩ fun v s =>
    v = .bool (decide (3 ∣ n)) ∧ 3 * s.steps ≤ 3 * t + 8 * n + logs (n + 2) + 21 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t
    have h1 : shorter n 3 ≤ 1 := shorter_le (by omega)
    enter
    split
    · next h => exact ⟨by simp only [decide_eq_decide]; omega, by omega⟩
    · next h =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
      have h2 : longest (m + 3 : Nat) 3 m ≤ (m + 3).log2 :=
        longest_log (by omega) (by omega) (by omega)
      have h3 : logs (m + 5) = logs (m + 2) + (m + 3).log2 + (m + 4).log2 + (m + 5).log2 := rfl
      have h4 : (m + 3).log2 ≤ (m + 4).log2 := log2_mono (by omega)
      have h5 : (m + 3).log2 ≤ (m + 5).log2 := log2_mono (by omega)
      step
      exact (ih m (by omega) _).mono fun v s ⟨h6, h7⟩ =>
        ⟨by rw [h6]; simp only [Val.bool.injEq, decide_eq_decide]; omega, by omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : reference.Answers (args n) fun d k =>
    Correct n d ∧ 3 * k ≤ 8 * n + logs (n + 2) + 21 := by
  simp only [Program.Answers, args, putAll, Data.put]
  exact (count_spec n 0).mono fun v s ⟨h1, h2⟩ => ⟨.bool _, h1, Data.says_bool (by simp), by omega⟩

end BetterBound.Problems.DivisibleByThree
