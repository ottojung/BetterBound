import BetterBound.Entry
import BetterBound.Problems.GridProduct.Reference

/-!
# Problem `grid-product`: multiply two grids of `#t` and `#f`

* **Distribution:** grids have size 16 on average: the size is k with probability
  (1/17) · (16/17)^k, and all pairs of grids of that size are equally likely.
* **Reference program:** works out each cell from a row of the first grid and a column of the
  second (`GridProduct/Reference.lean`).
-/

namespace BetterBound.Problems.GridProduct

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ k, Grid k × Grid k
  args x := args x.2.1 x.2.2
  Correct x := Correct x.2.1 x.2.2
  dist := Sized.geomUniform (fun k => Grid k × Grid k) 16

theorem oneAnswer : problem.OneAnswer := fun _ _ _ hd he => hd.trans he.symm

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 16 := sizedBy_sized (fun k => Grid k × Grid k) 16

/-- The program's bound, as polynomials in the size and its logarithm. -/
theorem bound (k : ℕ) : k * perRow k + k + k.log2 + 15 =
    Lists.polyAt [15, 36, 29, 34] k + Lists.polyAt [1, 3, 3, 2] k * (1 * k + 0).log2 := by
  simp only [Lists.polyAt, perRow, perCell, perPlace, one_mul, add_zero]; ring

/-- The reference program takes at most 1,385,148 steps on average. -/
theorem reference_certified : Certified problem reference 1385148 1 :=
  sizedBy.certify [15, 36, 29, 34] [1, 3, 3, 2] 1 0 6 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x.2.1 x.2.2).mono fun d n ⟨h1, h2⟩ => ⟨h1, by rw [bound] at h2; exact h2⟩)
    (by decide +kernel)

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
  budget := 2000000
  sample := [.vec [.bits [true, true], .bits [false, true]],
    .vec [.bits [true, false], .bits [true, true]]]

end BetterBound.Problems.GridProduct
