import BetterBound.Entry
import BetterBound.Problems.HalvingGame.Task

/-!
# Problem `halving-game`: can the first player win?

* **Distribution:** the length of the row is the largest of 1, 4, 16, 64, ... that is at most
  n + 1, where n has probability (1/1001) · (1000/1001)^n, 1,000 on average. Each cell is `#t` with
  probability 5/8, all independently.

With other chances one of the players wins nearly every long row. 5/8 is close to 0.618, the
chance that stays the same however long the row is: x = 1 - (1 - x²)².

The game asks for the value of a formula of "or" and "and" in turns, which is NC¹-complete.
S. Buss, "Algorithms for Boolean formula evaluation and for tree contraction", 1993, Theorem 5.1,
shows it for formulas that are full binary trees. There any mix of "or" and "and" can stand on a
level. Put one "or" and one "and" in the place of each: a or b = (a and a) or (b and b), and
a and b = (a and b) or (a and b).
-/

namespace BetterBound.Problems.HalvingGame

/-- How many turns each player has, for the number n that was drawn. -/
def turns (n : ℕ) : ℕ := (n + 1).log2 / 2

/-- A number from 0 to 7 for each cell. -/
abbrev Row (n : ℕ) := List.Vector (Fin 8) (4 ^ turns n)

/-- A cell is `#t` for 5 of the 8 numbers. -/
def cells {n : ℕ} (r : Row n) : List Bool := r.toList.map (· < 5)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ n, Row n
  args x := args (cells x.2)
  Correct x := Correct (turns x.1) (cells x.2)
  dist := Sized.geomUniform Row 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "halving-game"
  title := "The halving game: can the first player win?"
  summary := "The program takes a row of #t and #f. Its length is 1, 4, 16, 64 or another power \
    of 4. Two players take turns, and in each turn a player keeps the left or the right half of \
    the row, until one cell is left. If it is #t, the player who moved first wins, and otherwise \
    the other player does. The program returns #t if the first player can always win, and #f \
    otherwise. The length is the largest power of 4 that is at most n + 1, where n has \
    probability (1/1001) * (1000/1001)^n, which is 1,000 on average. Each cell is #t with \
    probability 5/8, all independently."
  severalAnswers := false
  budget := 2000000
  sample := [.bits [true, false, true, true]]

end BetterBound.Problems.HalvingGame
