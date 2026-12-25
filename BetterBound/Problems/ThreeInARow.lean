import BetterBound.Problems.Certify
import BetterBound.Problems.ThreeInARow.Reference

/-!
# Problem `three-in-a-row`: has this player won at noughts and crosses?

* **Input:** a board of 3 by 3 squares, row by row, in a row of 9 bits that
  register 0 refers to, 1 for a stone and 0 for none. Every other register
  holds 0.
* **Correct answer:** register 0 holds 1 if three stones stand in a row,
  across, down or diagonally (`Won`), and 0 if not.
* **Distribution:** all 512 boards are equally likely.
* **Size cap:** 10,240 bytes.
* **Reference program:** looks at all eight lines
  (`ThreeInARow/Reference.lean`). The kernel runs it on all 512 boards: it
  takes 33,280 steps in all, so its score is 33,280/512 = 65, which is the
  starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.ThreeInARow

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Fin 512
  init x := init x.val
  Correct x s := Correct x.val s
  dist := uniform (Fin 512)
  sizeCap := 10240

/-- The checker can run a program on every input, so a program needs no proof of its
own. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 512) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, fun _ h => answers_iff_of_decide.mpr h⟩⟩
  behaves _ := trivial

/-- The reference program's certificate: its score is at most 33,280/512 = 65 = B₀. -/
theorem reference_certified : Certified problem reference 65 1 :=
  everyInput.certify reference 1 (by decide +kernel)

end BetterBound.Problems.ThreeInARow
