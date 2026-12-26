import BetterBound.Data

/-!
# The task of `find-word`

The program takes a word, which is a vector of 16 values `#t` and `#f`, and a text, which is
such a vector of any length. It returns `#t` if the word appears in the text as 16 values in
a row, and `#f` if not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.FindWord

def args (word text : List Bool) : List Data := [.bits word, .bits text]

/-- The text is some values, then the word, then some more values. -/
def Appears (word text : List Bool) : Prop := ∃ before after, text = before ++ word ++ after

def Correct (word text : List Bool) (d : Data) : Prop := d.Says (Appears word text)

example : Appears [true, false] [false, true, false, false] := ⟨[false], [false], rfl⟩

end BetterBound.Problems.FindWord
