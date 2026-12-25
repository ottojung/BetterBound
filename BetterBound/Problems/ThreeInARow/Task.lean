import BetterBound.EveryInput

/-!
# The task of `three-in-a-row`

A board has 3 by 3 squares, and a player has put a stone on some of them. The
program takes the 9 squares, row by row, 1 for a stone and 0 for none, and
returns 1 if three stones stand in a row, across, down or diagonally, and 0 if
not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.ThreeInARow

open BetterBound

/-- The eight lines of three squares. The squares are numbered

    0 1 2
    3 4 5
    6 7 8 -/
def lines : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8), (0, 4, 8), (2, 4, 6)]

/-- Input `x`, from 0 to 511, is a board: its 9 binary digits, the lowest
first. -/
def board (x : Nat) : List Bool := digits 9 x

/-- Three stones stand in a row. -/
def Won (b : List Bool) : Prop :=
  ∃ l ∈ lines, b[l.1]? = some true ∧ b[l.2.1]? = some true ∧ b[l.2.2]? = some true

instance (b : List Bool) : Decidable (Won b) := by unfold Won; infer_instance

/-- Register 0 refers to the row of 9 squares. -/
def init (x : Nat) : State := rowInit (board x)

/-- A final state is correct if register 0 holds 1 when three stones stand in a
row, and 0 when not. -/
def Correct (x : Nat) (s : State) : Prop := answers (Won (board x)) s

example : Won [true, false, false, false, true, false, false, false, true] := by decide

/-- Every board, with its answer: the checker can run a program on all of them. -/
def listing : Listing where
  count := 512
  input x := .row (board x)
  answer x := .num (if Won (board x) then 1 else 0)

end BetterBound.Problems.ThreeInARow
