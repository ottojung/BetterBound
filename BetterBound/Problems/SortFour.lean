import BetterBound.Entry
import BetterBound.Problems.SortFour.Reference

/-!
# Problem `sort-four`: sort four numbers from 0 to 3

* **Distribution:** all 256 inputs are equally likely.
* **Reference program:** bubble sort (`SortFour/Reference.lean`).
-/

namespace BetterBound.Problems.SortFour

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 256
  args x := args x
  Correct x d := Correct x d
  dist := uniform (Fin 256)

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Sorts.unique

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 256) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, inOrder_correct _ (Fin.isLt x)⟩⟩
  behaves _ := trivial

/-- The reference program's exact average. -/
theorem reference_certified : Certified problem reference 185 2 :=
  everyInput.certify (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-four"
  title := "Sort four numbers from 0 to 3"
  summary := "The program takes a vector of four whole numbers from 0 to 3. It returns a \
    vector of the same numbers from the smallest to the largest, which may be the input \
    vector itself. All 256 inputs are equally likely."
  budget := 2000000
  sample := [.nums [3, 0, 2, 1]]

end BetterBound.Problems.SortFour
