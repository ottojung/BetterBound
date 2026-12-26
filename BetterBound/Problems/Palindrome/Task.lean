import BetterBound.Data

/-!
# The task of `palindrome`

The program takes a vector of `#t` and `#f`. It returns `#t` if the vector reads the same from
both ends, and `#f` if not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Palindrome

def args (x : List Bool) : List Data := [.bits x]

def Correct (x : List Bool) (d : Data) : Prop := d.Says (x.reverse = x)

end BetterBound.Problems.Palindrome
