import BetterBound.Entry
import BetterBound.Problems.FindWord.Task

/-!
# Problem `find-word`: does a word appear in a text?

* **Distribution:** a text has n values with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all words of 16 values and texts of one length are equally likely.
-/

namespace BetterBound.Problems.FindWord

/-- A word, and a text of n values. -/
abbrev WordAndText (n : ℕ) := List.Vector Bool 16 × List.Vector Bool n

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ n, WordAndText n
  args x := args x.2.1.toList x.2.2.toList
  Correct x := Correct x.2.1.toList x.2.2.toList
  dist := Sized.geomUniform WordAndText 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "find-word"
  title := "Does a word appear in a text?"
  summary := "The program takes a word and a text. The word is a vector of 16 values, each #t \
    or #f, and the text is a vector of such values of any length. The program returns #t if \
    the word appears in the text as 16 values in a row, and #f otherwise. Texts have 1,000 \
    values on average: the length is n with probability (1/1001) * (1000/1001)^n, and all \
    words and texts of that length are equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.bits [true, true, false, true, false, false, false, false,
      false, false, false, false, false, false, false, false],
    .bits [false, true, true, true, true, false, true, false, false, false, false, false,
      false, false, false, false, false, false, false, false]]

end BetterBound.Problems.FindWord
