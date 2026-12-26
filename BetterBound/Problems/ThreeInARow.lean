import BetterBound.Entry
import BetterBound.Problems.ThreeInARow.Reference

/-!
# Problem `three-in-a-row`: has this player won at noughts and crosses?

* **Distribution:** all 512 boards are equally likely.
* **Reference program:** looks at one line after another (`ThreeInARow/Reference.lean`).
-/

namespace BetterBound.Problems.ThreeInARow

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 512
  args x := args x
  Correct x d := Correct x d
  dist := uniform (Fin 512)

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 512) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, Data.says_bool decide_eq_true_iff⟩⟩
  behaves _ := trivial

/-- The reference program's exact average. -/
theorem reference_certified : Certified problem reference 15869 256 :=
  everyInput.certify (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "three-in-a-row"
  title := "Are there three in a row?"
  summary := "A board has 3 by 3 squares, and a player has put a stone on some of them. The \
    program takes a vector of the 9 squares, row by row, #t for a stone and #f for none. It \
    returns #t if three stones stand in a line, across, down or diagonally, and #f \
    otherwise. All 512 boards are equally likely."
  budget := 2000000
  sample := [.bits [true, false, false, false, true, false, false, false, true]]

end BetterBound.Problems.ThreeInARow
