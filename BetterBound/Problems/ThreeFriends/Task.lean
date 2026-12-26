import BetterBound.Data

/-!
# The task of `three-friends`

The program takes a number v of people, who are numbered 0, 1, …, v − 1, and a vector of the
pairs of friends among them. Each pair is a vector `(vector a b)` with a smaller than b, and is
there once. The program returns `#t` if three people are all friends with each other, and `#f`
if not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.ThreeFriends

/-- Pairs of friends: `(a, b)` says that `a` and `b` are friends, where `a` is smaller. -/
abbrev Pairs := List (Nat × Nat)

/-- Three people are all friends with each other. -/
def Three (pairs : Pairs) : Prop :=
  ∃ a b c, (a, b) ∈ pairs ∧ (a, c) ∈ pairs ∧ (b, c) ∈ pairs

/-- A list of pairs as a value: a vector of `(vector a b)`. -/
def pairsData (pairs : Pairs) : Data := .vec (pairs.map fun p => .vec [.int p.1, .int p.2])

def args (v : Nat) (pairs : Pairs) : List Data := [.int v, pairsData pairs]

def Correct (pairs : Pairs) (d : Data) : Prop := d.Says (Three pairs)

example : Three [(0, 1), (0, 2), (1, 2)] := ⟨0, 1, 2, by simp⟩

end BetterBound.Problems.ThreeFriends
