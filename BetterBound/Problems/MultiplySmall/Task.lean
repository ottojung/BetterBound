import BetterBound.EveryInput

/-!
# The task of `multiply-small`

The program takes two whole numbers from 0 to 15 and returns their product. This file uses only
Lean's core library.
-/

namespace BetterBound.Problems.MultiplySmall

/-- The two numbers of input `x`, from 0 to 255. -/
def first (x : Nat) : Nat := x % 16
def second (x : Nat) : Nat := x / 16

def args (x : Nat) : List Data := [.int (first x), .int (second x)]

def answer (x : Nat) : Data := .int (first x * second x)

/-- Every input, with its answer: a program can be run on all of them. -/
def listing : Listing := ⟨256, args, answer⟩

example : first 73 = 9 ∧ second 73 = 4 := by decide

end BetterBound.Problems.MultiplySmall
