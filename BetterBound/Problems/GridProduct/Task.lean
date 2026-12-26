import BetterBound.Data

/-!
# The task of `grid-product`

The program takes two square grids of `#t` and `#f` of the same size k, each a vector of k rows
of k cells, and returns their product, a grid of the same size. The cell in row i, column j of the
product is `#t` when an odd number of places l have `#t` both in row i, column l of the first
grid and in row l, column j of the second. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.GridProduct

/-- A grid of size `k`: the cell in row `i`, column `j` is `g i j`. -/
abbrev Grid (k : Nat) := Fin k → Fin k → Bool

/-- A grid as a value: a vector of its rows. -/
def gridData {k : Nat} (g : Grid k) : Data := .vec (List.ofFn fun i => .bits (List.ofFn (g i)))

/-- The product of two grids. -/
def product {k : Nat} (a b : Grid k) : Grid k := fun i j =>
  (List.finRange k).countP (fun l => a i l && b l j) % 2 = 1

def args {k : Nat} (a b : Grid k) : List Data := [gridData a, gridData b]

def Correct {k : Nat} (a b : Grid k) (d : Data) : Prop := d = gridData (product a b)

-- The rows #t #t and #f #t times the rows #t #f and #t #t are the rows #f #t and #t #t.
example : ∀ i j : Fin 2, product (fun i j => i ≤ j) (fun i j => j ≤ i) i j = decide (i = 1 ∨ j = 1) := by
  decide

end BetterBound.Problems.GridProduct
