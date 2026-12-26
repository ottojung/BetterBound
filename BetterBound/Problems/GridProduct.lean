import BetterBound.Problems.Entry
import BetterBound.Expectations
import BetterBound.Problems.GridProduct.Reference

/-!
# Problem `grid-product`: multiply two grids of 0s and 1s

* **Input:** two square grids of 0s and 1s of size k: k 1s, a 0, then the first
  grid and the second, each k · k bits row by row, in a row that register 0
  refers to. Every other register holds 0.
* **Correct answer:** register 0 refers to a row holding the product, k · k bits
  row by row, where 1 + 1 = 0 (`product`).
* **Distribution:** grids have size 16 on average: k has probability
  (1/17) · (16/17)^k, and all pairs of grids of that size are equally likely.
* **Reference program:** works out each cell of the product from a row of the
  first grid and a column of the second (`GridProduct/Reference.lean`). It takes
  at most `4 k⁴ + 13 k³ + 25 k² + 25 k + 29` steps. A cost of at most k^d has
  mean at most d! · 17^d, so its score is at most 8,416,134, which is the
  starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.GridProduct

open BetterBound

/-- Two grids of size n, one after the other. -/
abbrev Grids (n : ℕ) := List.Vector Bool (n * n + n * n)

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Σ n, Grids n
  init x := init x.1 (x.2.toList.take (x.1 * x.1)) (x.2.toList.drop (x.1 * x.1))
  Correct x s := Correct x.1 (x.2.toList.take (x.1 * x.1)) (x.2.toList.drop (x.1 * x.1)) s
  dist := Sized.geomUniform Grids 16
  sizeCap := 10240

/-- If every run on grids of size k halts correctly within the polynomial `cs`
of k (lowest coefficient first), the program is correct and its score is at
most `Lists.polyMean 16 cs`. -/
theorem certify_of_poly (p : Scheme.Program) (cs : List ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ k (a b : List Bool), a.length = k * k → b.length = k * k → ∃ f,
      (run p.code f (init k a b)).status = .halted ∧
      (run p.code f (init k a b)).steps ≤ Lists.polyAt cs k ∧
      Correct k a b (run p.code f (init k a b))) :
    Certified problem p (Lists.polyMean 16 cs) 1 := by
  refine certify_of_bound problem p (fun x => (Lists.polyAt cs x.1 : ℝ≥0∞)) _ 1
    hvalid hsize trivial (fun (x : Σ n, Grids n) => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h x.1 (x.2.toList.take (x.1 * x.1)) (x.2.toList.drop (x.1 * x.1))
      (by rw [List.length_take, List.Vector.toList_length]; generalize x.1 * x.1 = t; omega)
      (by rw [List.length_drop, List.Vector.toList_length]; generalize x.1 * x.1 = t; omega)
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    exact Sized.expect_poly_le Grids 16 _ cs (fun _ => le_rfl)

/-- The reference program's certificate: its score is at most 8,416,134 = B₀. -/
theorem reference_certified : Certified problem reference 8416134 1 :=
  certify_of_poly reference [29, 25, 25, 13, 4] reference_valid reference_size
    fun k a b ha hb => by
      obtain ⟨f, hh, hs, hc⟩ := reference_spec k a b ha hb
      refine ⟨f, hh, le_trans hs (le_of_eq ?_), hc⟩
      simp [Lists.polyAt, List.range_succ]
      ring

/-- What the site says about the problem. -/
def entry : Entry where
  id := "grid-product"
  title := "Multiply two grids of 0s and 1s"
  summary := "The program takes two square grids of 0s and 1s of size k, as a vector \
    of k 1s, a 0, then the first grid and the second, each k * k bits row by \
    row. It returns their product, k * k bits row by row, where 1 + 1 = 0: \
    the cell in row i, column j is 1 when an odd number of positions l have \
    a 1 in row i, column l of the first grid and in row l, column j of the \
    second. Grids have size 16 on average: k has probability (1/17) * \
    (16/17)^k, and all pairs of grids of that size are equally likely."
  budget := 2000000
  sample := .bits "11011011011"

theorem oneAnswer : OneAnswer problem := .row fun _ _ h => h

end BetterBound.Problems.GridProduct
