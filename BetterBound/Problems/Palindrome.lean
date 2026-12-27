import BetterBound.Entry
import BetterBound.Problems.Palindrome.Task

/-!
# Problem `palindrome`: does a vector read the same from both ends?

* **Distribution:** vectors have 1,000 cells on average, always an even number: 2n cells have
  probability (1/501) · (500/501)^n. Half of them are any vector of that length, all equally
  likely. The other half read the same from both ends: the first n cells are any cells, and the
  last n repeat them backwards.
-/

namespace BetterBound.Problems.Palindrome

/-- An input: 2n cells, and whether the last n are replaced by the first n backwards. -/
abbrev Draw (n : ℕ) := Bool × List.Vector Bool (2 * n)

/-- The cells of an input. -/
def row {n : ℕ} (x : Draw n) : List Bool :=
  if x.1 then x.2.toList.take n ++ (x.2.toList.take n).reverse else x.2.toList

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ n, Draw n
  args x := args (row x.2)
  Correct x := Correct (row x.2)
  dist := Sized.geomUniform Draw 500

/-- What the site says about the problem. -/
def entry : Entry where
  id := "palindrome"
  title := "Does a vector read the same both ways?"
  summary := "The program takes a vector of #t and #f. It returns #t if the vector equals \
    itself read backwards, and #f otherwise. The vector has 2n cells, where n has probability \
    (1/501) * (500/501)^n, so 1,000 cells on average. With probability 1/2 it is any vector \
    of that length, all equally likely. Otherwise its first n cells are any n cells, all \
    equally likely, and its last n cells repeat them backwards."
  severalAnswers := false
  budget := 2000000
  sample := [.bits [false, true, true, false]]

end BetterBound.Problems.Palindrome
