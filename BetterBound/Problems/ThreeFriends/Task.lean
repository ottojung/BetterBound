import BetterBound.Problems.Inputs

/-!
# The task of `three-friends`

The program gets a table that says who knows whom in a group of v people, and
returns 1 if there are three people who all know each other, and 0 if not. This
file uses only Lean's core library.

The row holds v 1s, then a 0, then the table, person by person: the bit in row a,
column b is 1 if a and b know each other. The table reads the same with rows and
columns exchanged, and nobody counts as knowing themselves.
-/

namespace BetterBound.Problems.ThreeFriends

open BetterBound

/-- Whether `a` and `b` know each other. The bits `r` say it for every two people,
at the place of the smaller number's row and the larger number's column. -/
def knows (v : Nat) (r : List Bool) (a b : Nat) : Bool :=
  a != b && r.getD (min a b * v + max a b) false

/-- The table, row by row. -/
def table (v : Nat) (r : List Bool) : List Bool :=
  (List.range v).flatMap fun a => (List.range v).map fun b => knows v r a b

/-- Register 0 refers to v 1s, a 0 and the table. -/
def init (v : Nat) (r : List Bool) : State :=
  rowInit (List.replicate v true ++ false :: table v r)

/-- Three of the people 0, 1, …, v − 1 all know each other. -/
def Three (v : Nat) (r : List Bool) : Prop :=
  ∃ a b c, a < v ∧ b < v ∧ c < v ∧ knows v r a b ∧ knows v r a c ∧ knows v r b c

/-- A final state is correct if register 0 holds 1 when three people all know each
other, and 0 when not. -/
def Correct (v : Nat) (r : List Bool) (s : State) : Prop := answers (Three v r) s

end BetterBound.Problems.ThreeFriends
