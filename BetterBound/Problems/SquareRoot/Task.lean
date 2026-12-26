import BetterBound.Data

/-!
# The task of `square-root`

The program takes a whole number n and returns the largest whole number r with r · r at most
n. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.SquareRoot

def args (n : Nat) : List Data := [.int n]

/-- The answer is a number whose square is at most n, while the square of the next number is
more than n. -/
def Correct (n : Nat) (d : Data) : Prop :=
  ∃ r : Nat, d = .int r ∧ r * r ≤ n ∧ n < (r + 1) * (r + 1)

example : Correct 20 (.int 4) := ⟨4, rfl, by decide, by decide⟩

end BetterBound.Problems.SquareRoot
