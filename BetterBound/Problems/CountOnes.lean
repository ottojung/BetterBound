import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.CountOnes.Reference

/-!
# Problem `count-ones`: how many of 8 bits are 1?

* **Input:** a row of 8 bits that register 0 refers to. Every other register holds 0.
* **Correct answer:** register 0 holds the number of 1s, from 0 to 8.
* **Distribution:** all 256 rows are equally likely.
* **Reference program:** looks at one bit after another (`CountOnes/Reference.lean`).
  It takes 56 steps on every row, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.CountOnes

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

/-- The reference program's certificate: its score is at most 56 = B₀. -/
theorem reference_certified : Certified problem reference 56 1 :=
  everyInput.certify reference 9 (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "count-ones"
  title := "How many of 8 bits are 1?"
  summary := "The program takes a vector of 8 bits and returns how many of them are 1, a \
    number from 0 to 8. All 256 vectors are equally likely."
  budget := 2000000
  sample := .bits "10110000"

theorem oneAnswer : OneAnswer problem := .number fun _ _ h => h

end BetterBound.Problems.CountOnes
