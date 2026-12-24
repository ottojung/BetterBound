import BetterBound.Problems.Inputs

/-!
# The task of `divisible-by-three`

The program takes a whole number n, 0 or more, and returns 1 if n is divisible
by 3 and 0 if it is not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.DivisibleByThree

open BetterBound

/-- Input `n` is in register 0; every other register holds 0. -/
def init (n : Nat) : State := numInit n

/-- A final state is correct if register 0 holds 1 when 3 divides `n`, and 0
when it does not. -/
def Correct (n : Nat) (s : State) : Prop := answers (n % 3 = 0) s

example : (12 : Nat) % 3 = 0 := rfl
example : ¬ (1000 : Nat) % 3 = 0 := by decide

end BetterBound.Problems.DivisibleByThree
