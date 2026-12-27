import BetterBound.Problems.AbundantNumber
import BetterBound.Certify
import BetterBound.Library.Divides

/-! # The starting program for `abundant-number`

It tries every smaller number d, and adds up those that divide n. To see whether d divides n,
it takes d away from n again and again.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.AbundantNumber

namespace Submission

open Divides

def program : Program := scheme_file! "program.scm"

/-- The sum of the numbers from 1 up to, but not including, `d` that divide `n`. -/
def below (n d : Nat) : Nat := ((List.range d).filter fun e => 1 ≤ e ∧ e ∣ n).sum

theorem below_succ {n d : Nat} (hd : 1 ≤ d) :
    below n (d + 1) = below n d + if d ∣ n then d else 0 := by
  unfold below
  rw [List.range_succ, List.filter_append, List.sum_append]
  congr 1
  by_cases h : d ∣ n <;> simp [h, hd]

theorem below_le (n d : Nat) : below n d ≤ d * d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [below, List.range_succ]
    · rw [below_succ hd, Nat.add_mul, Nat.mul_add]; split <;> omega

/-- What a number d costs, beside the rounds of `divides?`. -/
def perNumber (n : Nat) : Nat := 25 + 5 * n.log2

theorem add_spec (n k : Nat) : ∀ d t, d + k = n → 1 ≤ d →
    Calls program 1 [.int n, .int d, .int (below n d)] ⟨[], t⟩ fun v s =>
      v = .int (divisorSum n) ∧
        s.steps ≤ t + tries (10 + n.log2) n d k + k * perNumber n + n.log2 + 6 := by
  induction k with
  | zero =>
    intro d t hk hd
    obtain rfl : d = n := by omega
    have h1 : shorter d d ≤ d.log2 := shorter_log (by omega)
    enter
    rw [ite_eq_right (by omega)]
    exact ⟨rfl, by omega⟩
  | succ k ih =>
    intro d t hk hd
    have h1 : shorter d n ≤ n.log2 := shorter_log (by omega)
    have h2 : longest d 1 (d + 1 : Nat) ≤ n.log2 := longest_log (by omega) (by omega) (by omega)
    have h3 : d.log2 ≤ n.log2 := log2_mono (by omega)
    have h4 : (k + 1) * perNumber n = k * perNumber n + (25 + 5 * n.log2) := Nat.succ_mul ..
    have hs := below_succ (n := n) hd
    have next (t' : Nat) (ht : t' ≤ t + n / d * (10 + n.log2 + d.log2) + 25 + 5 * n.log2) :
        Calls program 1 [.int n, .int (d + 1 : Nat), .int (below n (d + 1))] ⟨[], t'⟩ fun v s =>
          v = .int (divisorSum n) ∧ s.steps ≤ t + (tries (10 + n.log2) n d (k + 1) +
            ((k + 1) * perNumber n + (n.log2 + 6))) :=
      (ih (d + 1) t' (by omega) (by omega)).mono fun v s ⟨h5, h6⟩ => ⟨h5, by rw [tries]; omega⟩
    enter
    rw [ite_eq_left (by omega)]
    refine (divides_spec (p := program) rfl hd [] n _ (Nat.le_refl n)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h5⟩
    step
    split
    · next h =>
      rw [ite_eq_left h] at hs
      have h6 : longest (below n d) d (below n d + d : Nat) ≤ 2 * n.log2 + 1 := by
        have h7 := below_le n (d + 1)
        have h8 := Nat.mul_le_mul (show d + 1 ≤ n by omega) (show d + 1 ≤ n by omega)
        have h9 := log2_mul_le n n
        have := longest_log (a := below n d) (b := d) (c := (below n d + d : Nat)) (n := n * n)
          (by omega) (by omega) (by omega)
        omega
      rw [← hs] at h6 ⊢
      refine next _ ?_; simp only at h5; omega
    · next h =>
      rw [show below n d = below n (d + 1) by simp [hs, h]]
      refine next _ ?_; simp only at h5; omega

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : program.Answers (args n) fun d t => Correct n d ∧
    t ≤ tries (10 + n.log2) n 1 (n - 1) + n * perNumber n + 2 * n.log2 + 11 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  match n with
  | 0 =>
    enter
    exact ⟨.bool false, rfl, Data.says_bool (by simp [Abundant, divisorSum]),
      by simp [tries, shorter]⟩
  | n + 1 =>
    refine (add_spec (n + 1) n 1 _ (by omega) (Nat.le_refl 1)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, h⟩
    step
    have h1 : shorter (n + 1 : Nat) (divisorSum (n + 1)) ≤ (n + 1).log2 := shorter_log (by omega)
    have h2 := Nat.succ_mul n (perNumber (n + 1))
    simp only [Nat.succ_eq_add_one] at h h2
    exact ⟨.bool _, rfl, Data.says_bool (by simp [Abundant]),
      by simp only [Nat.add_sub_cancel]; omega⟩

open Divides

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id (α := ℕ)

theorem sizedBy : SizedBy problem size 100000 := sizedBy_nat 100000

/-- 200 times the program's bound, as polynomials in n and the logarithm of n. -/
theorem bound (n : ℕ) :
    200 * (tries (10 + n.log2) n 1 (n - 1) + n * perNumber n + 2 * n.log2 + 11) ≤
      Lists.logsAt [[2200, 7165], [400, 2811], [0, 228]] n (1 * n + 0).log2 := by
  have h1 := tries_all (10 + n.log2) n n.log2
  have h2 := tries_mono (10 + n.log2) n 1 (j := n - 1) (k := 2 ^ (n.log2 + 1) - 1)
    (by have := Nat.lt_log2_self (n := n); omega)
  simp only [Lists.logsAt, Lists.polyAt, perNumber, one_mul, add_zero]
  linarith

/-- The program takes at most 63,363,765 steps on average. -/
theorem certificate : Certified problem program 63363765 1 :=
  sizedBy.certify_logs 200 [[2200, 7165], [400, 2811], [0, 228]] 1 0 17
    (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left 200 h2) (bound x)⟩)
    (by decide +kernel)

end Submission
