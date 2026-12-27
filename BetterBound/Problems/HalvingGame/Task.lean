import BetterBound.Data

/-!
# The task of `halving-game`

A row of 4^k cells, each `#t` or `#f`. Two players take turns, k turns each. In a turn a player
keeps the left or the right half of the row, and the other half is gone. In the end one cell is
left. The player who moved first wins if it is `#t`, and the other player wins if it is `#f`. The
program takes the row and returns `#t` if the first player can always win, and `#f` if the second
player can. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.HalvingGame

/-- What a player can keep of a row. -/
def halves (row : List Bool) : List (List Bool) :=
  [row.take (row.length / 2), row.drop (row.length / 2)]

/-- The first player can win when each player has `k` turns left: there is a half to keep from
which the first player can win whichever half of it the second player keeps. -/
def Wins : Nat → List Bool → Prop
  | 0, row => row = [true]
  | k + 1, row => ∃ half ∈ halves row, ∀ quarter ∈ halves half, Wins k quarter

def args (row : List Bool) : List Data := [.bits row]

/-- The row has `4 ^ k` cells. -/
def Correct (k : Nat) (row : List Bool) (d : Data) : Prop := d.Says (Wins k row)

-- the second player has a `#f` to keep in both halves
example : ¬ Wins 1 [true, false, false, true] := by simp [Wins, halves]
-- the first player keeps the right half
example : Wins 1 [true, false, true, true] := by simp [Wins, halves]

end BetterBound.Problems.HalvingGame
