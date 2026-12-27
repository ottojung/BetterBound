import BetterBound.Entry
import BetterBound.Problems.GreatestCommonDivisor.Task

/-!
# Problem `greatest-common-divisor`: what is the largest number that divides both?

* **Distribution:** all pairs of numbers from 0 to 65,535 are equally likely.
-/

namespace BetterBound.Problems.GreatestCommonDivisor

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 65536 × Fin 65536
  args x := args x.1 x.2
  Correct x := Correct x.1 x.2
  dist := uniform (Fin 65536 × Fin 65536)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "greatest-common-divisor"
  title := "What is the largest number that divides both?"
  summary := "The program takes two whole numbers from 0 to 65,535. It returns the largest \
    whole number that divides both. If one of them is 0, that is the other one. All pairs of \
    numbers are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.int 12, .int 18]

end BetterBound.Problems.GreatestCommonDivisor
