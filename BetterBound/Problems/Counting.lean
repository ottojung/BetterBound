import BetterBound.Rules

/-!
# What counting costs

A loop that counts up to n or down from n adds or subtracts at every number on the way. The
binary digits of these numbers cost `logs n` in all, a little less than n times the
logarithm of n. This file uses only Lean's core library.
-/

namespace BetterBound.Problems

/-- The sum of the logarithms of 1, 2, …, n. -/
def logs : Nat → Nat
  | 0 => 0
  | n + 1 => logs n + (n + 1).log2

theorem logs_add_pow (n : Nat) :
    logs (n + 1) + 2 ^ ((n + 1).log2 + 1) ≤ (n + 2) * (n + 1).log2 + 2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h1 : (n + 1).log2 ≤ (n + 1 + 1).log2 := log2_mono (by omega)
    have h2 : 2 ^ (n + 1 + 1).log2 ≤ n + 1 + 1 := Nat.log2_self_le (by omega)
    have h3 : n + 1 < 2 ^ ((n + 1).log2 + 1) := Nat.lt_log2_self
    have h4 : (n + 1 + 1).log2 ≤ (n + 1).log2 + 1 :=
      (Nat.pow_le_pow_iff_right (a := 2) (by omega)).mp (by omega)
    rw [logs]
    generalize (n + 1 + 1).log2 = k at *
    generalize (n + 1).log2 = l at *
    obtain rfl | rfl : k = l ∨ k = l + 1 := by omega
    · rw [show n + 1 + 2 = n + 2 + 1 from rfl, Nat.succ_mul]; omega
    · rw [Nat.pow_succ 2 (l + 1), show n + 1 + 2 = n + 2 + 1 from rfl, Nat.succ_mul,
        Nat.mul_succ (n + 2)]
      omega

theorem logs_le (n : Nat) : logs n + n ≤ (n + 1) * n.log2 + 1 := by
  cases n with
  | zero => decide
  | succ n =>
    have h1 := logs_add_pow n
    have h2 : n + 1 < 2 ^ ((n + 1).log2 + 1) := Nat.lt_log2_self
    rw [show n + 1 + 1 = n + 2 from rfl]; omega

end BetterBound.Problems
