import BetterBound.Problems.Inputs

/-!
# The task of `find-word`

The program takes a word of 16 bits and a text of any length, and returns 1 if
the word appears in the text, as 16 bits in a row, and 0 if it does not. This
file uses only Lean's core library.

The row the program gets holds the word, then the text.
-/

namespace BetterBound.Problems.FindWord

open BetterBound

/-- The length of the word. -/
def wordLength : Nat := 16

/-- Register 0 refers to the word followed by the text. -/
def init (word text : List Bool) : State := rowInit (word ++ text)

/-- `word` appears in `text`: the text is some bits, then the word, then more
bits. -/
def Appears (word text : List Bool) : Prop := ∃ a b, text = a ++ word ++ b

/-- A final state is correct if register 0 holds 1 when the word appears in the
text, and 0 when it does not. -/
def Correct (word text : List Bool) (s : State) : Prop := answers (Appears word text) s

example : Appears [true, false] [false, true, false, false] := ⟨[false], [false], rfl⟩

end BetterBound.Problems.FindWord
