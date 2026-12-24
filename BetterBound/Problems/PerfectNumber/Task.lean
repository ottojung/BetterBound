import BetterBound.Problems.Inputs

/-!
# The task of `perfect-number`

A number is perfect if it is the sum of the smaller numbers that divide it, such
as 6 = 1 + 2 + 3. The program takes a whole number n and returns 1 if n is
perfect, and 0 if it is not. Nobody knows whether an odd perfect number exists.
This file uses only Lean's core library.
-/

namespace BetterBound.Problems.PerfectNumber

open BetterBound

/-- The sum of the numbers from 1 up to, but not including, n that divide n. -/
def divisorSum (n : Nat) : Nat := ((List.range n).filter fun d => 1 ≤ d ∧ d ∣ n).sum

/-- `n` is at least 1 and is the sum of the smaller numbers that divide it. -/
def Perfect (n : Nat) : Prop := 1 ≤ n ∧ divisorSum n = n

/-- Register 0 holds the number n. -/
def init (n : Nat) : State := numInit n

/-- A final state is correct if register 0 holds 1 when n is perfect, and 0 when
it is not. -/
def Correct (n : Nat) (s : State) : Prop := answers (Perfect n) s

example : (List.range 500).filter (fun n => 1 ≤ n ∧ divisorSum n = n) = [6, 28, 496] := by
  decide +kernel

end BetterBound.Problems.PerfectNumber
