import BetterBound.Data

/-!
# The task of `abundant-number`

A number is abundant if the smaller numbers that divide it add up to more than the number
itself. The first one is 12, because 1 + 2 + 3 + 4 + 6 = 16. The program takes a whole number
n and returns `#t` if n is abundant, and `#f` if not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.AbundantNumber

/-- The sum of the numbers from 1 up to, but not including, n that divide n. -/
def divisorSum (n : Nat) : Nat := ((List.range n).filter fun d => 1 ≤ d ∧ d ∣ n).sum

/-- The smaller numbers that divide `n` add up to more than `n`. -/
def Abundant (n : Nat) : Prop := n < divisorSum n

def args (n : Nat) : List Data := [.int n]

def Correct (n : Nat) (d : Data) : Prop := d.Says (Abundant n)

example : (List.range 50).filter (fun n => n < divisorSum n) =
    [12, 18, 20, 24, 30, 36, 40, 42, 48] := by decide +kernel

end BetterBound.Problems.AbundantNumber
