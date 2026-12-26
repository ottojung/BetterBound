import BetterBound.Data

/-!
# The task of `contains-one`

The program takes a vector of `#t` and `#f`. It returns `#t` if the vector contains `#t`,
and `#f` if not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.ContainsOne

def args (x : List Bool) : List Data := [.bits x]

def Correct (x : List Bool) (d : Data) : Prop := d.Says (true ∈ x)

end BetterBound.Problems.ContainsOne
