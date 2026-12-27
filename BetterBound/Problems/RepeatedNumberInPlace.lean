import BetterBound.Entry
import BetterBound.Problems.RepeatedNumber

/-!
# Problem `repeated-number-in-place`: find a repeated number without a second list

The task of `repeated-number`, on the same lists, for programs that make no vector.
-/

namespace BetterBound.Problems.RepeatedNumberInPlace

open RepeatedNumber

/-- The problem. -/
noncomputable def problem : Problem :=
  { RepeatedNumber.problem with Behaves := Program.Without makers }

/-- What the site says about the problem. -/
def entry : Entry where
  id := "repeated-number-in-place"
  title := "Find a repeated number without a second list"
  summary := "The program takes a vector of whole numbers from 0 to 65,535. It returns #t if \
    some number is in the vector more than once, and #f otherwise. It may not make a vector, \
    so it may not use make-vector, vector or number->vector, but it may change the input \
    vector. Lists have 100 numbers on average: the length is n with probability \
    (1/101) * (100/101)^n, and all lists of one length are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.nums [5, 9, 5]]

end BetterBound.Problems.RepeatedNumberInPlace
