import BetterBound.Data

/-!
# The task of `sum-of-three-squares`

The program takes a whole number n and returns `#t` if n is the sum of three square numbers,
and `#f` if not. Zero counts as a square, so 5 = 4 + 1 + 0 is such a sum, and 7 is not. This
file uses only Lean's core library.
-/

namespace BetterBound.Problems.SumOfThreeSquares

/-- `n` is the sum of three squares. -/
def Sum (n : Nat) : Prop := ∃ a b c, a * a + b * b + c * c = n

def args (n : Nat) : List Data := [.int n]

def Correct (n : Nat) (d : Data) : Prop := d.Says (Sum n)

example : Sum 14 := ⟨1, 2, 3, rfl⟩

end BetterBound.Problems.SumOfThreeSquares
