import BetterBound.Problems.DivisibleByThree
import BetterBound.Certify
import BetterBound.Library.Counting

/-! # The starting program for `divisible-by-three`

It takes 3 away until the number is 0, 1 or 2, as a child counts.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.DivisibleByThree

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem count_spec (n : Nat) : ∀ t, Calls program 0 [.int n] ⟨[], t⟩ fun v s =>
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
theorem spec (n : Nat) : program.Answers (args n) fun d k =>
    Correct n d ∧ 3 * k ≤ 8 * n + logs (n + 2) + 21 := by
  simp only [Program.Answers, args, putAll, Data.put]
  exact (count_spec n 0).mono fun v s ⟨h1, h2⟩ => ⟨.bool _, h1, Data.says_bool (by simp), by omega⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- A bound on 3 times the steps, as polynomials in n and its logarithm. -/
theorem bound (n : ℕ) : 8 * n + logs (n + 2) + 21 ≤
    Lists.logsAt [[20, 7], [3, 1]] n (1 * n + 2).log2 := by
  have := logs_le (n + 2)
  simp only [Lists.logsAt, Lists.polyAt, one_mul, add_zero, mul_zero, mul_one]; linarith

/-- The program takes at most 6,002 steps on average. -/
theorem certificate : Certified problem program 6002 1 :=
  sizedBy.certify_logs 3 [[20, 7], [3, 1]] 1 2 10
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

end Submission
