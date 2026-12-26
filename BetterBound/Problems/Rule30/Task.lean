import BetterBound.Data

/-!
# The task of `rule-30`

An endless line of cells starts all white, apart from one black cell. At each step every cell
gets a new colour from its own colour and those of its two neighbours: it turns black if its
left neighbour is black, or else if it or its right neighbour is black, but not both ("left,
exclusive or, itself or right"). This is Stephen Wolfram's Rule 30. The program takes a whole
number n and returns `#t` if the cell where the black one started is black after n steps, and
`#f` if it is white. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Rule30

/-- Whether the cell `i` places to the right of the first black one is black after `n`
steps. -/
def black : Nat → Int → Bool
  | 0, i => i = 0
  | n + 1, i => black n (i - 1) ^^ (black n i || black n (i + 1))

def args (n : Nat) : List Data := [.int n]

def Correct (n : Nat) (d : Data) : Prop := d.Says (black n 0 = true)

-- the middle cell is black, black, white, black, black, black, white, white
example : (List.range 8).map (fun n => black n 0) =
    [true, true, false, true, true, true, false, false] := by decide +kernel

end BetterBound.Problems.Rule30
