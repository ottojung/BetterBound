import BetterBound.Entry
import BetterBound.Problems.LookUp.Task

/-!
# Problem `look-up`: is this number in a sorted list?

* **Distribution:** a list has n numbers with probability (1/1001) · (1000/1001)^n, 1,000
  on average. The number to look for and the numbers of the list are drawn from 0 to 1,023,
  all equally likely, and then the list is put in order.
-/

namespace BetterBound.Problems.LookUp

/-- The number to look for, and a list of `n` numbers before it is put in order. -/
abbrev Search (n : ℕ) := Fin 1024 × List.Vector (Fin 1024) n

/-- The numbers of the list, the smallest first. -/
def ordered {n : ℕ} (l : List.Vector (Fin 1024) n) : List ℕ := (l.toList.map Fin.val).mergeSort

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ n, Search n
  args x := args x.2.1 (ordered x.2.2)
  Correct x := Correct x.2.1 (ordered x.2.2)
  dist := Sized.geomUniform Search 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "look-up"
  title := "Is this number in a sorted list?"
  summary := "The program takes a whole number and a vector of whole numbers in order, the \
    smallest first. All numbers are from 0 to 1,023. It returns #t if the number is in the \
    vector, and #f otherwise. Lists have 1,000 numbers on average: the length is n with \
    probability (1/1001) * (1000/1001)^n. The number to look for and the numbers of the list \
    are drawn from 0 to 1,023, all equally likely, and then the list is put in order."
  severalAnswers := false
  budget := 2000000
  sample := [.int 7, .nums [2, 7, 9]]

end BetterBound.Problems.LookUp
