import BetterBound.Problems.Inputs

/-!
# The task of `balanced-brackets`

The program takes a row of brackets, where 1 stands for "(" and 0 for ")". It
returns 1 if every bracket has its partner, as in "(()())", and 0 if not. This
file uses only Lean's core library.
-/

namespace BetterBound.Problems.BalancedBrackets

open BetterBound

/-- A balanced row is empty, or it is "(", a balanced row, ")" and another
balanced row. -/
inductive Balanced : List Bool → Prop where
  | empty : Balanced []
  | pair (a b : List Bool) : Balanced a → Balanced b → Balanced (true :: a ++ false :: b)

/-- Register 0 refers to the row. -/
def init (x : List Bool) : State := rowInit x

/-- A final state is correct if register 0 holds 1 when the row is balanced, and
0 when it is not. -/
def Correct (x : List Bool) (s : State) : Prop := answers (Balanced x) s

example : Balanced [true, true, false, false] :=
  .pair [true, false] [] (.pair [] [] .empty .empty) .empty

end BetterBound.Problems.BalancedBrackets
