import BetterBound.Problems.Inputs

/-!
# The task of `reach`

A map has towns 0, 1, …, v − 1 and one-way roads between them. The program
takes a map and returns 1 if you can drive from the first town, 0, to the last
town, v − 1, along its roads, and 0 if you cannot. This file uses only Lean's
core library.

The roads are a grid of v · v bits, row by row: the bit in row i, column j is 1
if there is a road from town i to town j. The row the program gets starts with
v 1s and a 0, which say how many towns there are, then the grid.
-/

namespace BetterBound.Problems.Reach

open BetterBound

/-- There is a road from town `i` to town `j`. -/
def Road (v : Nat) (roads : List Bool) (i j : Nat) : Prop :=
  i < v ∧ j < v ∧ roads[i * v + j]? = some true

/-- You can drive from town `a` to town `b`: they are the same town, or there
is a road from `a` to a town from which you can drive to `b`. -/
inductive Drive (v : Nat) (roads : List Bool) : Nat → Nat → Prop
  | here (a : Nat) : Drive v roads a a
  | road {a b c : Nat} : Road v roads a b → Drive v roads b c → Drive v roads a c

/-- Register 0 refers to `v` 1s, a 0, then the grid of roads. -/
def init (v : Nat) (roads : List Bool) : State :=
  rowInit (List.replicate v true ++ false :: roads)

/-- A final state is correct if register 0 holds 1 when you can drive from town
0 to town `v - 1`, and 0 when you cannot. -/
def Correct (v : Nat) (roads : List Bool) (s : State) : Prop :=
  answers (Drive v roads 0 (v - 1)) s

-- three towns, roads 0 → 1 and 1 → 2
example : Drive 3 [false, true, false, false, false, true, false, false, false] 0 2 :=
  .road (b := 1) ⟨by decide, by decide, rfl⟩ (.road (b := 2) ⟨by decide, by decide, rfl⟩ (.here 2))

end BetterBound.Problems.Reach
