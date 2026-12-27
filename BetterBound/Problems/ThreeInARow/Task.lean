import BetterBound.Library.EveryInput

/-!
# The task of `three-in-a-row`

A board has 3 by 3 squares, and a player has put a stone on some of them. The program takes
a vector of the 9 squares, row by row, `#t` for a stone and `#f` for none. It returns `#t` if
three stones stand in a line, across, down or diagonally, and `#f` if not. This file uses only
Lean's core library.
-/

namespace BetterBound.Problems.ThreeInARow

/-- The eight lines of three squares. The squares are numbered

    0 1 2
    3 4 5
    6 7 8 -/
def lines : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8), (0, 4, 8), (2, 4, 6)]

/-- Three stones stand in a line. -/
def Won (board : List Bool) : Prop :=
  ∃ l ∈ lines, board[l.1]? = some true ∧ board[l.2.1]? = some true ∧ board[l.2.2]? = some true

instance (board : List Bool) : Decidable (Won board) := by unfold Won; infer_instance

/-- Input `x`, from 0 to 511: its 9 binary digits, the lowest first. -/
def board (x : Nat) : List Bool := (List.range 9).map x.testBit

def args (x : Nat) : List Data := [.bits (board x)]

def Correct (x : Nat) (d : Data) : Prop := d.Says (Won (board x))

/-- All inputs with their answers, for proofs that go through them. -/
def listing : Listing := ⟨512, args, fun x => .bool (Won (board x))⟩

example : Won [true, false, false, false, true, false, false, false, true] := by decide
example : ¬ Won [true, true, false, false, false, true, false, false, true] := by decide

end BetterBound.Problems.ThreeInARow
