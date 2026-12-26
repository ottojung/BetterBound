import BetterBound.Data

/-!
# The task of `reach`

A map has towns 0, 1, …, v − 1 and one-way roads between them. The program takes v and a
vector of the roads, each a vector `(vector a b)` of the town it starts in and the town it
ends in. It returns `#t` if you can drive from the first town to the last one, and `#f` if
not. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Reach

/-- Roads: `(a, b)` is a one-way road from town `a` to town `b`. -/
abbrev Roads := List (Nat × Nat)

/-- You can drive from town `a` to town `b`. -/
inductive Drive (roads : Roads) : Nat → Nat → Prop
  | here (a : Nat) : Drive roads a a
  | road {a b c : Nat} : (a, b) ∈ roads → Drive roads b c → Drive roads a c

/-- A list of roads as a value: a vector of `(vector a b)`. -/
def roadsData (roads : Roads) : Data := .vec (roads.map fun r => .vec [.int r.1, .int r.2])

def args (v : Nat) (roads : Roads) : List Data := [.int v, roadsData roads]

def Correct (v : Nat) (roads : Roads) (d : Data) : Prop := d.Says (Drive roads 0 (v - 1))

end BetterBound.Problems.Reach
