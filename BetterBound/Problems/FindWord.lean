import BetterBound.Entry
import BetterBound.Problems.FindWord.Reference

/-!
# Problem `find-word`: does a word appear in a text?

* **Distribution:** a text has n values with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all words of 16 values and texts of one length are equally likely.
* **Reference program:** tries every place and compares all 16 values there
  (`FindWord/Reference.lean`).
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

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 1000 := sizedBy_sized WordAndText 1000

/-- The program's bound, as polynomials in the length of the text and a logarithm. -/
theorem bound (n : ℕ) : n * perPlace n + 2 * (n + 16).log2 + 11 =
    Lists.polyAt [11, 620] n + Lists.polyAt [2, 19] n * (1 * n + 16).log2 := by
  simp only [Lists.polyAt, perPlace, perValue, one_mul]; ring

/-- The reference program takes at most 828,456 steps on average. -/
theorem reference_certified : Certified problem reference 828456 1 :=
  sizedBy.certify [11, 620] [2, 19] 1 16 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x.2.1.toList x.2.2.toList x.2.1.toList_length).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, by rw [x.2.2.toList_length, bound] at h2; exact h2⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "find-word"
  title := "Does a word appear in a text?"
  summary := "The program takes a word and a text. The word is a vector of 16 values, each #t \
    or #f, and the text is a vector of such values of any length. The program returns #t if \
    the word appears in the text as 16 values in a row, and #f otherwise. Texts have 1,000 \
    values on average: the length is n with probability (1/1001) * (1000/1001)^n, and all \
    words and texts of that length are equally likely."
  budget := 2000000
  sample := [.bits [true, true, false, true, false, false, false, false,
      false, false, false, false, false, false, false, false],
    .bits [false, true, true, true, true, false, true, false, false, false, false, false,
      false, false, false, false, false, false, false, false]]

end BetterBound.Problems.FindWord
