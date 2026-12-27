import BetterBound.Entry
import BetterBound.Problems.EditDistance.Task

/-!
# Problem `edit-distance`: the edit distance between two strands of DNA

* **Distribution:** the first strand has 100 letters on average: its length is n with
  probability (1/101) · (100/101)^n, and each letter is any of the four with equal chance. The
  second strand is the first with a few changes: each letter is kept with probability 13/16, and
  otherwise, with probability 1/16 each, replaced by a random letter, taken out, or followed by
  a random letter put in. An input gives each letter of the first strand a roll from 0 to 15 and
  a spare letter, which say what happens there (`second`).
-/

namespace BetterBound.Problems.EditDistance

/-- One letter of the first strand, its roll and its spare letter. -/
abbrev Site := Fin 4 × Fin 16 × Fin 4

/-- The first strand. -/
def first (x : List Site) : List ℕ := x.map fun e => e.1.val

/-- What a letter becomes: at roll 0 it is replaced by the spare letter, at roll 1 it is taken
out, at roll 2 the spare letter is put in after it, and otherwise it is kept. -/
def piece (e : Site) : List ℕ :=
  if e.2.1 = 0 then [e.2.2.val] else if e.2.1 = 1 then [] else if e.2.1 = 2 then
    [e.1.val, e.2.2.val] else [e.1.val]

/-- The second strand. -/
def second (x : List Site) : List ℕ := x.flatMap piece

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Site
  args x := args (first x) (second x)
  Correct x := Correct (first x) (second x)
  dist := Lists.geomUniform Site 100

/-- What the site says about the problem. -/
def entry : Entry where
  id := "edit-distance"
  title := "Edit distance between two strands of DNA"
  summary := "A strand of DNA is a vector of letters, and each letter is a whole number from \
    0 to 3, for A, C, G and T. The program takes two strands. It returns the fewest \
    single-letter changes that turn the first into the second, where a change puts in, takes \
    out or replaces one letter. The first strand has 100 letters on average: its length is n \
    with probability (1/101) * (100/101)^n, and its letters are random. The second is the first \
    with a few random changes: each letter is kept with probability 13/16, and otherwise, with \
    probability 1/16 each, replaced by a random letter, taken out, or followed by a random \
    letter put in. Two strands that this cannot give, such as (vector 0 1) and \
    (vector 3 3 3 3 3), never come up."
  severalAnswers := false
  budget := 2000000
  sample := [.nums [0, 3, 1], .nums [0, 1]]

end BetterBound.Problems.EditDistance
