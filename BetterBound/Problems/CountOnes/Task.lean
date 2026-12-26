import BetterBound.EveryInput

/-!
# The task of `count-ones`

The program takes a vector of 8 values, each `#t` or `#f`, and returns how many are `#t`. This
file uses only Lean's core library.
-/

namespace BetterBound.Problems.CountOnes

/-- Input `x`, from 0 to 255: its 8 binary digits, the lowest first. -/
def bits (x : Nat) : List Bool := (List.range 8).map x.testBit

def args (x : Nat) : List Data := [.bits (bits x)]

def answer (x : Nat) : Data := .int ((bits x).count true : Nat)

/-- Every input, with its answer: a program can be run on all of them. -/
def listing : Listing := ⟨256, args, answer⟩

example : bits 13 = [true, false, true, true, false, false, false, false] := by decide +kernel

end BetterBound.Problems.CountOnes
