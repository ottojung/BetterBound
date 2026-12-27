import BetterBound.Entry
import BetterBound.Problems.GridProduct.Task

/-!
# Problem `grid-product`: multiply two grids of `#t` and `#f`

* **Distribution:** grids have size 16 on average: the size is k with probability
  (1/17) · (16/17)^k, and all pairs of grids of that size are equally likely.
-/

namespace BetterBound.Problems.GridProduct

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ k, Grid k × Grid k
  args x := args x.2.1 x.2.2
  Correct x := Correct x.2.1 x.2.2
  dist := Sized.geomUniform (fun k => Grid k × Grid k) 16

/-- What the site says about the problem. -/
def entry : Entry where
  id := "grid-product"
  title := "Multiply two grids of #t and #f"
  summary := "The program takes two square grids of the same size k. Each grid is a vector of \
    k rows, and each row is a vector of k cells, #t or #f. The program returns their product, \
    a grid of the same size. The cell in row i, column j of the product is #t when an odd \
    number of places l have #t both in row i, column l of the first grid and in row l, \
    column j of the second, and #f otherwise. Grids have size 16 on average: the size is k \
    with probability (1/17) * (16/17)^k, and all pairs of grids of that size are equally \
    likely."
  severalAnswers := false
  budget := 2000000
  sample := [.vec [.bits [true, true], .bits [false, true]],
    .vec [.bits [true, false], .bits [true, true]]]

end BetterBound.Problems.GridProduct
