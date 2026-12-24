import BetterBound.Problems.Inputs

/-!
# The task of `rule-30`

An endless line of cells starts all white, apart from one black cell. At each
step every cell gets a new colour from its own colour and those of its two
neighbours: it turns black if its left neighbour is black, or else if it or its
right neighbour is black, but not both ("left, exclusive or, itself or right").
This is Stephen Wolfram's Rule 30. The program takes a whole number n and returns
the colour of the cell where the black one started, after n steps: 1 for black
and 0 for white. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Rule30

open BetterBound

/-- Whether the cell `i` places to the right of the first black one is black
after `n` steps. -/
def black : Nat → Int → Bool
  | 0, i => i = 0
  | n + 1, i => black n (i - 1) ^^ (black n i || black n (i + 1))

/-- Register 0 holds the number of steps. -/
def init (n : Nat) : State := numInit n

/-- A final state is correct if register 0 holds 1 when the middle cell is black
after n steps, and 0 when it is white. -/
def Correct (n : Nat) (s : State) : Prop := answers (black n 0 = true) s

-- the middle column starts 1, 1, 0, 1, 1, 1, 0, 0
example : (List.range 8).map (fun n => black n 0) =
    [true, true, false, true, true, true, false, false] := by decide +kernel

end BetterBound.Problems.Rule30
