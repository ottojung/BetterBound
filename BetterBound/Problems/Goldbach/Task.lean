import BetterBound.Problems.Prime.Task

/-!
# The task of `goldbach`

The program takes a whole number m, 0 or more. It returns `#t` if every even number from 4 to
m is the sum of two primes, and `#f` if one is not. Goldbach's conjecture says that every even
number from 4 on is, so the answer would always be `#t`, but nobody has proved it. This file
uses only Lean's core library.
-/

namespace BetterBound.Problems.Goldbach

open Prime (IsPrime)

/-- `n` is the sum of two primes. -/
def SumOfTwoPrimes (n : Nat) : Prop := ∃ p q, IsPrime p ∧ IsPrime q ∧ p + q = n

/-- Every even number from 4 to `m` is the sum of two primes. -/
def UpTo (m : Nat) : Prop := ∀ n, 4 ≤ n → n ≤ m → n % 2 = 0 → SumOfTwoPrimes n

/-- Goldbach's conjecture: every even number from 4 on is the sum of two primes. -/
def Conjecture : Prop := ∀ m, UpTo m

def args (m : Nat) : List Data := [.int m]

def Correct (m : Nat) (d : Data) : Prop := d.Says (UpTo m)

/-- If Goldbach's conjecture holds, `#t` is always right. -/
theorem correct_of_conjecture (h : Conjecture) (m : Nat) : Correct m (.bool true) :=
  Data.says_bool (by simpa using h m)

end BetterBound.Problems.Goldbach
