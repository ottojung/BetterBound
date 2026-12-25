import BetterBound.Problems.Certify
import BetterBound.Problems.SortFour.Reference

/-!
# Problem `sort-four`: sort four numbers from 0 to 3

* **Input:** four numbers from 0 to 3, two bits each, the lower bit first, in a
  row of 8 bits that register 0 refers to. Every other register holds 0.
* **Correct answer:** register 0 refers to a row of 8 bits holding the four
  numbers in order, smallest first, in the same form.
* **Distribution:** all 256 inputs are equally likely.
* **Size cap:** 10,240 bytes.
* **Reference program:** bubble sort with six compare-and-swap steps
  (`SortFour/Reference.lean`). The kernel runs it on all 256 inputs: it takes
  35,420 steps in all, so its score is 35,420/256 = 8,855/64, about 138.4, which
  is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.SortFour

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Fin 256
  init x := init x.val
  Correct x s := Correct x.val s
  dist := uniform (Fin 256)
  sizeCap := 10240

/-- The checker can run a program on every input, so a program needs no proof of its
own. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 256) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, fun _ h => h⟩⟩
  behaves _ := trivial

/-- The reference program's certificate: its score is at most 35,420/256, which is
8,855/64 = B₀. -/
theorem reference_certified : Certified problem reference 8855 64 :=
  everyInput.certify reference 1 (by decide +kernel)

end BetterBound.Problems.SortFour
