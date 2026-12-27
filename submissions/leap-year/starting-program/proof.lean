import BetterBound.Problems.LeapYear
import BetterBound.Certify

/-! # The starting program for `leap-year`

It takes 400 away from the year as often as possible, then 100 from what is left, and then 4.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.LeapYear

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- What is left of `n`, and the steps it takes. `n` has at most `k + 1` binary digits, and `d` has
at most `l + 1`. -/
theorem rest {d k l : Nat} (hd : 0 < d) (hl : d < 2 ^ (l + 1)) (n : Nat) : ∀ t, n < 2 ^ (k + 1) →
    Calls program 0 [.int n, .int d] ⟨[], t⟩ fun v s =>
      v = .int (n % d : Nat) ∧ s.heap = [] ∧ s.steps ≤ t + n / d * (10 + (k + l)) + 6 + l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn
    have h1 : shorter n d ≤ l := shorter_le (by omega)
    enter
    split
    · next hlt => exact ⟨by rw [Nat.mod_eq_of_lt hlt], by omega⟩
    · next hlt =>
      have h2 : longest n d (n - d) ≤ k := longest_le (by omega) (by omega) (by omega)
      have hdiv : n / d = (n - d) / d + 1 := Nat.div_eq_sub_div hd (by omega)
      rw [show (n : Int) - d = (n - d : Nat) by omega] at h2 ⊢
      rw [hdiv, Nat.succ_mul, Nat.mod_eq_sub_mod (by omega)]
      exact (ih (n - d) (by omega) _ (by omega)).mono fun v s ⟨h3, h4, h5⟩ => ⟨h3, h4, by omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (y : Nat) : program.Answers (args y) fun d n =>
    Correct y d ∧ n ≤ y / 400 * (18 + y.log2) + 547 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  refine (rest (d := 400) (k := y.log2) (l := 8) (by omega) (by omega) y _ Nat.lt_log2_self).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, rfl, h1⟩
  dsimp only at h1
  step
  refine (rest (d := 100) (k := 8) (l := 6) (by omega) (by omega) (y % 400) _ (by omega)).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, rfl, h2⟩
  dsimp only at h2
  have h3 : y % 400 / 100 * (10 + (8 + 6)) ≤ 3 * (10 + (8 + 6)) := Nat.mul_le_mul_right _ (by omega)
  have h4 : y / 400 * (10 + (y.log2 + 8)) = y / 400 * (18 + y.log2) := by congr 1; omega
  step
  split
  · next h =>
    refine ⟨.bool _, rfl, Data.says_bool ?_, by omega⟩
    simp only [Leap, decide_eq_true_eq]; omega
  · next h =>
    refine (rest (d := 4) (k := 6) (l := 2) (by omega) (by omega) (y % 400 % 100) _ (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h5⟩
    dsimp only at h5
    have h6 : y % 400 % 100 / 4 * (10 + (6 + 2)) ≤ 24 * (10 + (6 + 2)) := Nat.mul_le_mul_right _ (by omega)
    step
    refine ⟨.bool _, rfl, Data.says_bool ?_, by omega⟩
    simp only [Leap, decide_eq_true_eq]; omega

/-- The size of an input, which decides how likely it is. The year is one more. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1999 := sizedBy_nat 1999

/-- 400 times the program's bound, as polynomials in the size, one for each power of the logarithm. -/
theorem bound (n : ℕ) : 400 * ((n + 1) / 400 * (18 + (n + 1).log2) + 547) ≤
    Lists.logsAt [[218818, 18], [1, 1]] n (1 * n + 1).log2 := by
  have := Nat.mul_le_mul_right (18 + (n + 1).log2) (Nat.mul_div_le (n + 1) 400)
  simp only [Lists.logsAt, Lists.polyAt, one_mul, mul_zero, add_zero]
  linarith

/-- The program takes at most 697 steps on average. -/
theorem certificate : Certified problem program 697 1 :=
  sizedBy.certify_logs 400 [[218818, 18], [1, 1]] 1 1 11
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec (x + 1)).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, (Nat.mul_le_mul_left _ h2).trans (bound x)⟩)
    (by decide +kernel)

end Submission
