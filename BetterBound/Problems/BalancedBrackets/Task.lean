import BetterBound.Data

/-!
# The task of `balanced-brackets`

The program takes a vector of brackets, `#t` for "(" and `#f` for ")". It returns `#t` if every
bracket has its partner, as in "(()())", and `#f` if not. This file uses only Lean's core
library.
-/

namespace BetterBound.Problems.BalancedBrackets

/-- A balanced row is empty, or it is "(", a balanced row, ")" and another balanced row. -/
inductive Balanced : List Bool → Prop where
  | empty : Balanced []
  | pair (a b : List Bool) : Balanced a → Balanced b → Balanced (true :: a ++ false :: b)

def args (x : List Bool) : List Data := [.bits x]

def Correct (x : List Bool) (d : Data) : Prop := d.Says (Balanced x)

example : Balanced [true, true, false, false] :=
  .pair [true, false] [] (.pair [] [] .empty .empty) .empty

end BetterBound.Problems.BalancedBrackets
