import BetterBound.Data

/-!
# The task of `multiply`

The program takes two whole numbers, 0 or more, and returns their product. This file uses
only Lean's core library.
-/

namespace BetterBound.Problems.Multiply

def args (a b : Nat) : List Data := [.int a, .int b]

def Correct (a b : Nat) (d : Data) : Prop := d = .int (a * b)

end BetterBound.Problems.Multiply
