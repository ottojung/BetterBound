import BetterBound.Data

/-!
# The task of `rule-110`

A row of 2n + 1 cells, each black (`#t`) or white (`#f`). In a round every cell that has two
neighbours gets a new colour from its own colour and theirs: it turns black if it or its right
neighbour is black, but not if all three are. This is Rule 110, in Stephen Wolfram's numbering.
The two cells at the ends lack a neighbour and drop out, so n rounds leave one cell, which was in
the middle. The program takes the row and returns `#t` if that cell is black, and `#f` if it is
white. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Rule110

/-- The new colour of a cell, from the old ones of its left neighbour, itself and its right
neighbour. -/
def turnsBlack (left here right : Bool) : Bool :=
  (here || right) && !(left && here && right)

/-- The row after one round. -/
def next : List Bool → List Bool
  | left :: here :: right :: rest => turnsBlack left here right :: next (here :: right :: rest)
  | _ => []

/-- The row after `n` rounds. -/
def after : Nat → List Bool → List Bool
  | 0, row => row
  | n + 1, row => after n (next row)

def args (row : List Bool) : List Data := [.bits row]

/-- The row has `2 * n + 1` cells. -/
def Correct (n : Nat) (row : List Bool) (d : Data) : Prop := d.Says (after n row = [true])

-- the rule for the neighbourhoods 111, 110, ..., 000, whose digits are the number 110
example : [turnsBlack true true true, turnsBlack true true false, turnsBlack true false true,
    turnsBlack true false false, turnsBlack false true true, turnsBlack false true false,
    turnsBlack false false true, turnsBlack false false false] =
    [false, true, true, false, true, true, true, false] := by decide

example : after 2 [true, false, false, true, true] = [true] := by decide

end BetterBound.Problems.Rule110
