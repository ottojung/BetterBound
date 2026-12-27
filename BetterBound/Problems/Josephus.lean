import BetterBound.Entry
import BetterBound.Problems.Josephus.Task

/-!
# Problem `josephus`: who is left in the circle?

* **Distribution:** circles have 1,000 people on average: x + 1 people have probability
  (1/1000) · (999/1000)^x.
-/

namespace BetterBound.Problems.Josephus

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args x := args (x + 1)
  Correct x := Correct (x + 1)
  dist := Nats.geom 999

/-- What the site says about the problem. -/
def entry : Entry where
  id := "josephus"
  title := "Who is left in the circle?"
  summary := "People numbered 1, 2, ..., n stand in a circle. Going round from person 1, every \
    second person who is still there steps out: 2, 4, 6 and so on, until one person is left. \
    The program takes n, 1 or more, and returns the number of the last person. The mean of n \
    is 1,000: x + 1 people have probability (1/1000) * (999/1000)^x."
  severalAnswers := false
  budget := 2000000
  sample := [.int 5]

end BetterBound.Problems.Josephus
