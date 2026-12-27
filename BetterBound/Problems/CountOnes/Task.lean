import BetterBound.Data

/-!
# The task of `count-ones`

The program takes a vector of `#t` and `#f`, and returns how many of its cells are `#t`. This
file uses only Lean's core library.
-/

namespace BetterBound.Problems.CountOnes

def args (x : List Bool) : List Data := [.bits x]

def Correct (x : List Bool) (d : Data) : Prop := d = .int (x.count true)

end BetterBound.Problems.CountOnes
