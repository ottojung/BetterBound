import BetterBound.Entry
import BetterBound.Problems.Rule110.Task

/-!
# Problem `rule-110`: is the middle cell black?

* **Distribution:** the number of rounds is n with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all rows of 2n + 1 cells are equally likely.

Predicting Rule 110 is P-complete: T. Neary and D. Woods, "P-completeness of cellular automaton
Rule 110", ICALP 2006. There the number of rounds is written in unary, and the cells outside the
input repeat two fixed words. In n rounds a cell only hears of cells at most n places away, so the
2n + 1 cells around it say it all, and writing them down takes logarithmic space.
-/

namespace BetterBound.Problems.Rule110

/-- A row for n rounds. -/
abbrev Row (n : ℕ) := List.Vector Bool (2 * n + 1)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ n, Row n
  args x := args x.2.toList
  Correct x := Correct x.1 x.2.toList
  dist := Sized.geomUniform Row 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "rule-110"
  title := "Rule 110: is the middle cell black?"
  summary := "The program takes a row of 2n + 1 cells, each black (#t) or white (#f). In each of \
    n rounds every cell that has two neighbours gets a new colour from the old colours: it turns \
    black if it or its right neighbour is black, but not if it and both neighbours are. The two \
    cells at the ends drop out, so after n rounds only the middle cell is left. This is Rule 110, \
    in Stephen Wolfram's numbering. The program returns #t if that cell is black, and #f \
    otherwise. The mean of n is 1,000: n has probability (1/1001) * (1000/1001)^n, and all rows \
    of 2n + 1 cells are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.bits [true, false, false, true, true]]

end BetterBound.Problems.Rule110
