import BetterBound.Problems.Inputs

/-!
# The task of `twin-primes-between-squares`

Two prime numbers are twins if one is 2 more than the other, such as 11 and 13.
The program takes a whole number n and returns 1 if there are twin primes between
n · n and (n + 1) · (n + 1), and 0 if there are not. Nobody knows whether the
answer is yes for every n above 122. If it is, there are infinitely many twin
primes. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.TwinPrimes

open BetterBound

/-- `p` is at least 2 and only 1 and `p` divide it. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- There are twin primes between the squares of `n` and `n + 1`. -/
def Twins (n : Nat) : Prop :=
  ∃ p, n * n < p ∧ p + 2 < (n + 1) * (n + 1) ∧ Prime p ∧ Prime (p + 2)

/-- Register 0 holds the number n. -/
def init (n : Nat) : State := numInit n

/-- A final state is correct if register 0 holds 1 when there are twin primes
between the two squares, and 0 when there are not. -/
def Correct (n : Nat) (s : State) : Prop := answers (Twins n) s

end BetterBound.Problems.TwinPrimes
