import BetterBound.Problems.SquareRoot
import BetterBound.Certify
import BetterBound.Library.Counting

/-! # The starting program for `square-root`

The squares 0, 1, 4, 9, 16, … are 1, 3, 5, 7, … apart. So the program takes 1, then 3, then 5
and so on away from n, and counts how often that works.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.SquareRoot

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem climb_spec {n : Nat} (m : Nat) : ∀ r t, m + r * r = n →
    Calls program 0 [.int m, .int (2 * r + 1 : Nat), .int r] ⟨[], t⟩ fun v s =>
      ∃ q : Nat, v = .int q ∧ q * q ≤ n ∧ n < (q + 1) * (q + 1) ∧
        s.steps + r * (17 + n.log2) + 3 * logs r ≤
          t + q * (17 + n.log2) + 3 * logs q + q.log2 + 7 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro r t hm
    have hn : (r + 1) * (r + 1) = r * r + (2 * r + 1) := by
      simp only [Nat.succ_mul, Nat.mul_succ]; omega
    have h1 : shorter m (2 * r + 1 : Nat) ≤ r.log2 + 1 := by
      have : r < 2 ^ (r.log2 + 1) := Nat.lt_log2_self
      exact shorter_le (by rw [Nat.pow_succ]; omega)
    have h2 : r.log2 ≤ (r + 1).log2 := log2_mono (by omega)
    have h3 : longest (2 * r + 1 : Nat) 2 (2 * r + 3 : Nat) ≤ (r + 1).log2 + 1 := by
      have : r + 1 < 2 ^ ((r + 1).log2 + 1) := Nat.lt_log2_self
      apply longest_le <;> rw [Nat.pow_succ] <;> omega
    have h4 : longest r 1 (r + 1 : Nat) ≤ (r + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h5 : logs (r + 1) = logs r + (r + 1).log2 := rfl
    have h6 : (r + 1) * (17 + n.log2) = r * (17 + n.log2) + (17 + n.log2) := Nat.succ_mul ..
    enter
    split
    · next h => exact ⟨r, rfl, by omega, by omega, by omega⟩
    · next h =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 * r + 1 ≤ m by omega)
      have h7 : longest (m + (2 * r + 1) : Nat) (2 * r + 1 : Nat) m ≤ n.log2 :=
        longest_log (by omega) (by omega) (by omega)
      rw [show ((m + (2 * r + 1) : Nat) : Int) - (2 * r + 1 : Nat) = m by omega]
      exact (ih m (by omega) (r + 1) _ (by omega)).mono fun v s ⟨q, h8, h9, h10, h11⟩ =>
        ⟨q, h8, h9, h10, by omega⟩

/-- The steps for a root `q` lie below a straight line in its square. -/
theorem below_line (q : Nat) :
    1000 * ((15 + 5 * q.log2) * q + 4 * q.log2 + 11) ≤ 44 * (q * q) + 20501544 := by
  by_cases h : q < 2048
  · have : (List.range 2048).all (fun q => decide
        (1000 * ((15 + 5 * q.log2) * q + 4 * q.log2 + 11) ≤ 44 * (q * q) + 20501544)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp this q (List.mem_range.mpr h))
  · have h1 := log2_le_line 11 q
    have h2 := Nat.mul_le_mul_right q (show 1000 * (15 + 5 * q.log2) + 4000 ≤ 44 * q by omega)
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at h2
    omega

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : program.Answers (args n) fun d k =>
    Correct n d ∧ 1000 * k ≤ 44 * n + 20501544 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  refine (climb_spec n 0 _ (Nat.add_zero n)).mono fun v s ⟨q, h1, h2, h3, h4⟩ =>
    ⟨.int q, h1, ⟨q, rfl, h2, h3⟩, ?_⟩
  have h5 := below_line q
  have h6 := logs_le q
  have h7 : n.log2 ≤ 2 * q.log2 + 1 := by
    by_cases h0 : n = 0
    · subst h0; exact Nat.zero_le _
    have h : q + 1 ≤ 2 ^ (q.log2 + 1) := Nat.lt_log2_self
    refine Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr (Nat.lt_of_lt_of_le h3 ?_))
    rw [show (2 * q.log2 + 1).succ = (q.log2 + 1) + (q.log2 + 1) by omega, Nat.pow_add]
    exact Nat.mul_le_mul h h
  have h8 : q * (17 + n.log2) ≤ q * (18 + 2 * q.log2) := Nat.mul_le_mul_left _ (by omega)
  have h9 : (15 + 5 * q.log2) * q = 15 * q + 5 * (q * q.log2) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm q.log2]
  have h10 : q * (18 + 2 * q.log2) = 18 * q + 2 * (q * q.log2) := by
    rw [Nat.mul_add, Nat.mul_comm q 18, Nat.mul_left_comm]
  rw [Nat.succ_mul] at h6
  simp only [logs, Nat.zero_mul, Nat.mul_zero] at h4
  omega

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000000 := sizedBy_nat 1000000

/-- A bound on 1,000 times the steps, as a polynomial in n. -/
theorem bound (n : ℕ) : 44 * n + 20501544 ≤
    Lists.logsAt [[20501544, 44]] n (0 * n + 0).log2 := by
  simp only [Lists.logsAt, Lists.polyAt]; omega

/-- The program takes at most 64,502 steps on average. -/
theorem certificate : Certified problem program 64502 1 :=
  sizedBy.certify_logs 1000 [[20501544, 44]] 0 0 0
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

end Submission
