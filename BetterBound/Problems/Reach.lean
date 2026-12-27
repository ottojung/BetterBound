import BetterBound.Entry
import BetterBound.Problems.Reach.Task

/-!
# Problem `reach`: can you drive from the first town to the last?

* **Distribution:** maps have 16 towns on average: v towns have probability
  (1/16) · (15/16)^(v − 1). For each pair of towns there is a road from the first to the
  second with probability 1/8, all independently.
-/

namespace BetterBound.Problems.Reach

/-- A map of n + 1 towns: a number from 0 to 7 for each pair of towns. -/
abbrev Map (n : ℕ) := List.Vector (Fin 8) ((n + 1) * (n + 1))

/-- There is a road where the number is 0, so for one pair in eight. -/
def roadsOf {n : ℕ} (m : Map n) : Roads :=
  ((List.finRange ((n + 1) * (n + 1))).filter fun k => m.get k = 0).map
    fun k => (k.val / (n + 1), k.val % (n + 1))

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ n, Map n
  args x := args (x.1 + 1) (roadsOf x.2)
  Correct x := Correct (x.1 + 1) (roadsOf x.2)
  dist := Sized.geomUniform Map 15

/-- What the site says about the problem. -/
def entry : Entry where
  id := "reach"
  title := "Can you drive from the first town to the last?"
  summary := "A map has towns 0, 1, ..., v - 1 and one-way roads between them. The program \
    takes v and a vector of roads. Each road is a vector of two towns: the one it starts in \
    and the one it ends in. The program returns #t if you can drive from town 0 to town \
    v - 1, and #f otherwise. Maps have 16 towns on average: v towns have probability \
    (1/16) * (15/16)^(v - 1). For each two towns a and b, equal or not, there is a road from \
    a to b with probability 1/8, all independently."
  severalAnswers := false
  budget := 2000000
  sample := [.int 3, .vec [.nums [0, 1], .nums [1, 2]]]

end BetterBound.Problems.Reach
