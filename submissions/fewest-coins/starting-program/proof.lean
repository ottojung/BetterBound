import BetterBound.Problems.FewestCoins
import BetterBound.Certify

/-! # The starting program for `fewest-coins`

It pays with the largest coin that fits, again and again. For these four coins that is always
best.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.FewestCoins

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- The number of coins the program pays. -/
def greedy (n : Nat) : Nat := n / 25 + n % 25 / 10 + n % 25 % 10 / 5 + n % 25 % 10 % 5

theorem greedy_pays (n : Nat) : Pays (greedy n) n :=
  ⟨n % 25 % 10 % 5, n % 25 % 10 / 5, n % 25 / 10, n / 25, by omega, by unfold greedy; omega⟩

/-- One more coin of any kind raises the number the program pays by at most 1. -/
theorem greedy_add (n : Nat) : greedy (n + 1) ≤ greedy n + 1 ∧ greedy (n + 5) ≤ greedy n + 1 ∧
    greedy (n + 10) ≤ greedy n + 1 ∧ greedy (n + 25) ≤ greedy n + 1 := by
  unfold greedy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem greedy_least (n k : Nat) (h : Pays k n) : greedy n ≤ k := by
  obtain ⟨a, b, c, d, rfl, rfl⟩ := h
  have hd : greedy (25 * d) ≤ d := by unfold greedy; omega
  have hc : greedy (25 * d + 10 * c) ≤ d + c := by
    induction c with
    | zero => exact hd
    | succ c ih => have := (greedy_add (25 * d + 10 * c)).2.2.1; exact Nat.le_trans this (by omega)
  have hb : greedy (25 * d + 10 * c + 5 * b) ≤ d + c + b := by
    induction b with
    | zero => exact hc
    | succ b ih =>
      have := (greedy_add (25 * d + 10 * c + 5 * b)).2.1; exact Nat.le_trans this (by omega)
  have ha : greedy (25 * d + 10 * c + 5 * b + a) ≤ d + c + b + a := by
    induction a with
    | zero => exact hb
    | succ a ih =>
      have := (greedy_add (25 * d + 10 * c + 5 * b + a)).1; exact Nat.le_trans this (by omega)
  rw [show a + 5 * b + 10 * c + 25 * d = 25 * d + 10 * c + 5 * b + a by omega]
  omega

/-- The largest coin that fits is one of those that the program pays. -/
theorem greedy_coin (m : Nat) : (0 < m → m < 5 → greedy m = greedy (m - 1) + 1) ∧
    (5 ≤ m → m < 10 → greedy m = greedy (m - 5) + 1) ∧
    (10 ≤ m → m < 25 → greedy m = greedy (m - 10) + 1) ∧
    (25 ≤ m → greedy m = greedy (m - 25) + 1) := by
  by_cases h : m < 25
  · have : ∀ m, m < 25 → (0 < m → m < 5 → greedy m = greedy (m - 1) + 1) ∧
        (5 ≤ m → m < 10 → greedy m = greedy (m - 5) + 1) ∧
        (10 ≤ m → m < 25 → greedy m = greedy (m - 10) + 1) := by decide +kernel
    have := this m h
    exact ⟨this.1, this.2.1, this.2.2, by omega⟩
  · refine ⟨by omega, by omega, by omega, fun _ => ?_⟩
    have h1 : m % 25 = (m - 25) % 25 := by omega
    have h2 : m / 25 = (m - 25) / 25 + 1 := by omega
    unfold greedy; rw [h1, h2]; omega

theorem coin_spec {m : Nat} (hm : m ≠ 0) (t : Nat) :
    Calls program 0 [.int m] ⟨[], t⟩ fun v s => ∃ c : Nat, v = .int c ∧ s.heap = [] ∧
      c ≤ m ∧ 0 < c ∧ greedy m = greedy (m - c) + 1 ∧ s.steps ≤ t + 21 := by
  have h1 : shorter m 5 ≤ 2 := shorter_le (by omega)
  have h2 : shorter m 10 ≤ 3 := shorter_le (by omega)
  obtain ⟨c1, c5, c10, c25⟩ := greedy_coin m
  have h3 : shorter m 25 ≤ 4 := shorter_le (by omega)
  enter
  split
  · exact ⟨1, rfl, by omega, by omega, c1 (by omega) (by omega), by omega⟩
  split
  · exact ⟨5, rfl, by omega, by omega, c5 (by omega) (by omega), by omega⟩
  split
  · exact ⟨10, rfl, by omega, by omega, c10 (by omega) (by omega), by omega⟩
  · exact ⟨25, rfl, by omega, by omega, c25 (by omega), by omega⟩

/-- What one coin costs, for an amount of `n` cents. -/
def perCoin (n : Nat) : Nat := 29 + 2 * (n + 77).log2

/-- The number of coins is much shorter than the amount. -/
theorem log2_greedy {n k : Nat} (h : k ≤ greedy n) : k.log2 + 4 ≤ (n + 77).log2 := by
  by_cases h0 : k = 0
  · subst h0; exact (Nat.le_log2 (by omega)).mpr (by simp)
  · refine (Nat.le_log2 (by omega)).mpr ?_
    have := Nat.log2_self_le h0
    rw [Nat.pow_add]; unfold greedy at h; omega

/-- `pay` with `m` cents left of `n`. -/
theorem pay_spec {n : Nat} (m : Nat) : ∀ k t, m ≤ n → k + greedy m = greedy n →
    Calls program 1 [.int m, .int k] ⟨[], t⟩ fun v s =>
      v = .int (greedy n) ∧ s.steps ≤ t + greedy m * perCoin n + 5 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k t hm hk
    enter
    split
    · next h => subst h; exact ⟨congrArg (fun k : Nat => Val.int k) hk, by omega⟩
    · next h =>
      refine (coin_spec h _).mono ?_
      rintro _ ⟨_, _⟩ ⟨c, rfl, rfl, h1, h2, h3, hs⟩
      have h4 : longest m c (m - c : Nat) ≤ (n + 77).log2 :=
        longest_log (by omega) (by omega) (by omega)
      have h5 : longest k 1 (k + 1 : Nat) ≤ (k + 1).log2 :=
        longest_log (by omega) (by omega) (by omega)
      have h6 := log2_greedy (n := n) (k := k + 1) (by omega)
      have h7 : (greedy (m - c) + 1) * perCoin n =
          greedy (m - c) * perCoin n + (29 + 2 * (n + 77).log2) := Nat.succ_mul ..
      step
      rw [show (m : Int) - c = (m - c : Nat) by omega, h3, h7]
      exact (ih (m - c) (by omega) (k + 1) _ (by omega) (by omega)).mono fun v s ⟨h8, h9⟩ =>
        ⟨h8, by simp only at hs; omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : program.Answers (args n) fun d k =>
    Correct n d ∧ k ≤ greedy n * perCoin n + 6 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  exact (pay_spec n 0 _ (Nat.le_refl _) (Nat.zero_add _)).mono fun v s ⟨h1, h2⟩ =>
    ⟨.int _, h1, ⟨_, rfl, greedy_pays n, greedy_least n⟩, by omega⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- A bound on 25 times the steps, as polynomials in the amount and a logarithm. -/
theorem bound (n : ℕ) : 25 * (greedy n * perCoin n + 6) ≤
    Lists.logsAt [[3949, 29], [262, 2]] n (1 * n + 77).log2 := by
  have h : 25 * greedy n ≤ n + 131 := by
    have : ∀ r < 25, 25 * (r / 10 + r % 10 / 5 + r % 10 % 5) ≤ r + 131 := by decide
    have := this (n % 25) (Nat.mod_lt n (by omega))
    unfold greedy; omega
  calc _ = 25 * greedy n * perCoin n + 150 := by ring
    _ ≤ (n + 131) * perCoin n + 150 := by gcongr
    _ = _ := by simp only [Lists.logsAt, Lists.polyAt, perCoin, one_mul]; ring

/-- The program takes at most 2,306 steps on average. -/
theorem certificate : Certified problem program 2306 1 :=
  sizedBy.certify_logs 25 [[3949, 29], [262, 2]] 1 77 10
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, (Nat.mul_le_mul_left 25 h2).trans (bound x)⟩)
    (by decide +kernel)

end Submission
