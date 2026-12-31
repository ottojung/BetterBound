import BetterBound.Entry
import BetterBound.Problems.ThreeSat.Task

/-!
# Problem `three-sat`: can this expression be true?

* **Distribution:** there are 51 conditions on average, about 4.26 for each unknown, where
  random puzzles are hardest to settle. The number of conditions is m with probability
  (1/52) · (51/52)^m, and all lists of m conditions are equally likely.
-/

namespace BetterBound.Problems.ThreeSat

/-- An unknown, and whether the statement says that it is true. -/
abbrev Statement := Fin 12 × Bool

/-- The number that stands for a statement. -/
def number (s : Statement) : ℤ := if s.2 then s.1 + 1 else -(s.1 + 1)

abbrev Three := Statement × Statement × Statement

def condition (c : Three) : Condition := (number c.1, number c.2.1, number c.2.2)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Three
  args x := args (x.map condition)
  Correct x := Correct (x.map condition)
  dist := Lists.geomUniform Three 51

/-- What the site says about the problem. -/
def entry : Entry where
  id := "three-sat"
  title := "3-SAT: can this expression be true?"
  summary := "The program takes a Boolean expression as a vector of clauses, joined by 'and'. Each clause \
    is a vector of three whole numbers from -12 to 12, without 0, joined by 'or': 7 stands for \
    variable 7, and -7 for 'not variable 7'. The program returns #t if the 12 variables can be \
    set to true or false so that every clause is true, and #f otherwise. The number of clauses \
    is m with probability (1/52) * (51/52)^m, which is 51 on average, and each of the three \
    numbers is any of the 24, all equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.vec [.ints [3, -7, 12], .ints [-3, -3, 5]]]

end BetterBound.Problems.ThreeSat
