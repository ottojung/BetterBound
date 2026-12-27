import BetterBound.Entry
import BetterBound.Problems.ThreeInARow.Task

/-!
# Problem `three-in-a-row`: has this player won at noughts and crosses?

* **Distribution:** all 512 boards are equally likely.
-/

namespace BetterBound.Problems.ThreeInARow

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 512
  args x := args x
  Correct x d := Correct x d
  dist := uniform (Fin 512)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "three-in-a-row"
  title := "Are there three in a row?"
  summary := "A board has 3 by 3 squares, and a player has put a stone on some of them. The \
    program takes a vector of the 9 squares, row by row, #t for a stone and #f for none. It \
    returns #t if three stones stand in a line, across, down or diagonally, and #f \
    otherwise. All 512 boards are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.bits [true, false, false, false, true, false, false, false, true]]

end BetterBound.Problems.ThreeInARow
