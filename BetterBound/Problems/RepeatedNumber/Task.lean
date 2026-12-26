import BetterBound.Data

/-!
# The task of `repeated-number` and `repeated-number-in-place`

The program takes a vector of whole numbers from 0 to 65,535. It returns `#t` if some number
is in the vector more than once, and `#f` if all are different. This file uses only Lean's
core library.
-/

namespace BetterBound.Problems.RepeatedNumber

def args (x : List Nat) : List Data := [.nums x]

/-- Some number stands at two places of the list. -/
def Repeated (x : List Nat) : Prop := ∃ n a b c, x = a ++ n :: b ++ n :: c

def Correct (x : List Nat) (d : Data) : Prop := d.Says (Repeated x)

example : Repeated [7, 5, 9, 5] := ⟨5, [7], [9], [], rfl⟩

end BetterBound.Problems.RepeatedNumber
