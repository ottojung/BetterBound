import BetterBound.Problems.Inputs

/-!
# The task of `grid-product`

The program takes two square grids of 0s and 1s of the same size k and returns
their product, where adding is done the way 0s and 1s add with no carry:
1 + 1 = 0. The cell in row i, column j of the product is 1 when an odd number
of positions l have a 1 both in row i, column l of the first grid and in row l,
column j of the second. This file uses only Lean's core library.

A grid is k · k bits, row by row. The row the program gets starts with k 1s and
a 0, which say the size, then the first grid, then the second. The answer is the
product grid, k · k bits, row by row.
-/

namespace BetterBound.Problems.GridProduct

open BetterBound

/-- The cell in row `i`, column `j` of a grid of size `k`. -/
def cell (k : Nat) (g : List Bool) (i j : Nat) : Bool := g.getD (i * k + j) false

/-- Whether an odd number of the bits are 1. -/
def parity : List Bool → Bool
  | [] => false
  | b :: bs => xor b (parity bs)

/-- The product of grids `a` and `b` of size `k`, row by row. -/
def product (k : Nat) (a b : List Bool) : List Bool :=
  (List.range (k * k)).map fun t =>
    parity ((List.range k).map fun l => cell k a (t / k) l && cell k b l (t % k))

/-- Register 0 refers to `k` 1s, a 0, then the two grids. -/
def init (k : Nat) (a b : List Bool) : State :=
  rowInit (List.replicate k true ++ false :: (a ++ b))

/-- A final state is correct if register 0 refers to a row holding the product. -/
def Correct (k : Nat) (a b : List Bool) (s : State) : Prop := answerRow s = some (product k a b)

-- [[1,1],[0,1]] times [[1,0],[1,1]] is [[0,1],[1,1]]
example : product 2 [true, true, false, true] [true, false, true, true] =
    [false, true, true, true] := rfl

end BetterBound.Problems.GridProduct
