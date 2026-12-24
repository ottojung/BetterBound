import BetterBound.Problems.Prime.Task

/-!
# The task of `goldbach`

The program takes an even number n of at least 4 and returns a prime p such
that n − p is prime too, so that n = p + (n − p) is a sum of two primes. If
there is no such prime, it returns 0. Goldbach's conjecture says that there
always is one, but nobody has proved it. This file uses only Lean's core
library.
-/

namespace BetterBound.Problems.Goldbach

open BetterBound BetterBound.Problems.Prime

/-- `p` splits `n` into two primes, `p` and `n - p`. -/
def Split (n p : Nat) : Prop := p ≤ n ∧ IsPrime p ∧ IsPrime (n - p)

/-- `n` is the sum of two primes. -/
def SumOfTwoPrimes (n : Nat) : Prop := ∃ p, Split n p

/-- Goldbach's conjecture: every even number from 4 on is the sum of two
primes. -/
def Conjecture : Prop := ∀ x, SumOfTwoPrimes (2 * x + 4)

/-- Input `x` stands for the even number `2 x + 4`, which register 0 holds;
every other register holds 0. -/
def init (x : Nat) : State := numInit (2 * x + 4)

/-- A final state is correct if register 0 holds a prime `p` that splits
`2 x + 4` into two primes, or 0 if no prime does. -/
def Correct (x : Nat) (s : State) : Prop :=
  (∃ p, Split (2 * x + 4) p ∧ s.regs 0 = .num (p : Int)) ∨
    (¬ SumOfTwoPrimes (2 * x + 4) ∧ s.regs 0 = .num 0)

-- 28 = 5 + 23
example : Split 28 5 := by
  refine ⟨by decide, ⟨by decide, fun d h => ?_⟩, ⟨by decide, fun d h => ?_⟩⟩
  · exact (by decide : ∀ d < 6, d ∣ 5 → d = 1 ∨ d = 5) d (by have := Nat.le_of_dvd (by decide) h; omega) h
  · exact (by decide : ∀ d < 24, d ∣ 23 → d = 1 ∨ d = 23) d
      (by have := Nat.le_of_dvd (by decide) h; omega) h

end BetterBound.Problems.Goldbach
