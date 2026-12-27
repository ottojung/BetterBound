import BetterBound.Entry
import BetterBound.Problems.SortBytes

/-!
# Problem `sort-bytes-low-memory`: sort a list of bytes without a second list

The task of `sort-bytes`, on the same lists, for programs that make no vector.
-/

namespace BetterBound.Problems.SortBytesLowMemory

open SortBytes

/-- The problem. -/
noncomputable def problem : Problem := { SortBytes.problem with Behaves := Program.Without makers }

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-bytes-low-memory"
  title := "Sort a list of bytes without a second list"
  summary := "The program takes a vector of whole numbers from 0 to 255. It returns a \
    vector of the same numbers from the smallest to the largest. It may not make a vector, \
    so it may not use make-vector, vector or number->vector, and it has to sort inside the \
    input vector. Lists have 1,000 numbers on average: the length is n with probability \
    (1/1001) * (1000/1001)^n, and all lists of one length are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.nums [200, 3, 77]]

end BetterBound.Problems.SortBytesLowMemory
