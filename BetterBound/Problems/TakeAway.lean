import BetterBound.Entry
import BetterBound.Problems.TakeAway.Task

/-!
# Problem `take-away`: can the first player win?

* **Distribution:** n has probability (1/1001) · (1000/1001)^n, 1,000 on average.
-/

namespace BetterBound.Problems.TakeAway

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "take-away"
  title := "Can the first player win?"
  summary := "Two players take turns to take 1, 3 or 4 stones from a pile, and whoever takes \
    the last stone wins. The program takes the number of stones n, 0 or more, and returns #t \
    if the player who moves first can always win, and #f otherwise. With no stones the first \
    player has already lost. The mean of n is 1,000: n has probability \
    (1/1001) * (1000/1001)^n."
  severalAnswers := false
  budget := 2000000
  sample := [.int 7]

end BetterBound.Problems.TakeAway
