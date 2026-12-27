import BetterBound.Data

/-!
# The task of `middle-of-three`

The program takes three whole numbers, 0 or more, and returns the middle one: the one that is
second when they are put in order. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.MiddleOfThree

/-- `m` is the second of the numbers `a`, `b` and `c` when they are put in order. -/
def Middle (a b c m : Nat) : Prop :=
  ∃ low high, [low, m, high].Perm [a, b, c] ∧ low ≤ m ∧ m ≤ high

def args (a b c : Nat) : List Data := [.int a, .int b, .int c]

def Correct (a b c : Nat) (d : Data) : Prop := ∃ m : Nat, d = .int m ∧ Middle a b c m

example : Middle 6 1 4 4 := ⟨1, 6, by decide, by decide, by decide⟩
example : Middle 5 2 5 5 := ⟨2, 5, by decide, by decide, by decide⟩

end BetterBound.Problems.MiddleOfThree
