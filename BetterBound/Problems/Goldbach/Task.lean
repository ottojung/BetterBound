import BetterBound.Problems.Prime.Task

/-!
# The task of `goldbach`

The program takes a whole number m, 0 or more, and returns 1 if every even
number from 4 to m is the sum of two primes, and 0 if one is not. Goldbach's
conjecture says that every even number from 4 on is, so the answer would always
be 1, but nobody has proved it. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Goldbach

open BetterBound BetterBound.Problems.Prime

/-- `n` is the sum of two primes. -/
def SumOfTwoPrimes (n : Nat) : Prop := ∃ p q, IsPrime p ∧ IsPrime q ∧ p + q = n

/-- Every even number from 4 to `m` is the sum of two primes. -/
def UpTo (m : Nat) : Prop := ∀ n, 4 ≤ n → n ≤ m → n % 2 = 0 → SumOfTwoPrimes n

/-- Goldbach's conjecture: every even number from 4 on is the sum of two
primes. -/
def Conjecture : Prop := ∀ m, UpTo m

/-- Input `m` is in register 0; every other register holds 0. -/
def init (m : Nat) : State := numInit m

/-- A final state is correct if register 0 holds 1 when every even number from
4 to `m` is the sum of two primes, and 0 when one is not. -/
def Correct (m : Nat) (s : State) : Prop := answers (UpTo m) s

end BetterBound.Problems.Goldbach
