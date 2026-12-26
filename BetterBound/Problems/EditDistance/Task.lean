import BetterBound.Data

/-!
# The task of `edit-distance`

How different are two strands of DNA? A strand is a vector of letters, and a letter is a whole
number from 0 to 3, for A, C, G and T. The program takes two strands and returns the fewest
single-letter changes that turn the first into the second. A change puts in one letter, takes
out one letter, or replaces one letter with another. This number is the edit distance, or
Levenshtein distance. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.EditDistance

/-- One change turns the first strand into the second. -/
inductive Change : List Nat → List Nat → Prop
  | putIn (l r : List Nat) (a : Nat) : Change (l ++ r) (l ++ a :: r)
  | takeOut (l r : List Nat) (a : Nat) : Change (l ++ a :: r) (l ++ r)
  | replace (l r : List Nat) (a b : Nat) : Change (l ++ a :: r) (l ++ b :: r)

/-- `Changes n s t`: `n` changes, one after another, turn `s` into `t`. -/
inductive Changes : Nat → List Nat → List Nat → Prop
  | none (s : List Nat) : Changes 0 s s
  | one {n : Nat} {s t u : List Nat} : Change s t → Changes n t u → Changes (n + 1) s u

def args (s t : List Nat) : List Data := [.nums s, .nums t]

/-- `d` is the number of changes it takes, and fewer are not enough. -/
def Correct (s t : List Nat) (d : Data) : Prop :=
  ∃ n : Nat, d = .int n ∧ Changes n s t ∧ ∀ m, Changes m s t → n ≤ m

-- ACGT turns into AGT by one change: take out the C.
example : Changes 1 [0, 1, 2, 3] [0, 2, 3] := .one (.takeOut [0] [2, 3] 1) (.none _)

end BetterBound.Problems.EditDistance
