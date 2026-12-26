import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.AddTwo.Reference

/-!
# Problem `add-two`: add two numbers from 0 to 15

* **Input:** two numbers from 0 to 15, four bits each, the lowest bit first, in a row
  of 8 bits that register 0 refers to. Every other register holds 0.
* **Correct answer:** register 0 holds their sum, from 0 to 30.
* **Distribution:** all 256 pairs are equally likely.
* **Reference program:** adds what each bit is worth (`AddTwo/Reference.lean`). It
  takes 12,288 steps on all 256 pairs together, so its score is 48, which is the
  starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.AddTwo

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

/-- The reference program's certificate: its score is at most 12,288/256 = 48 = B₀. -/
theorem reference_certified : Certified problem reference 48 1 :=
  everyInput.certify reference 1 (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "add-two"
  title := "Add two small numbers"
  summary := "The program takes a vector of 8 bits that holds two numbers from 0 to 15, \
    four bits each, the lowest bit first. It returns their sum as a number. \
    All 256 pairs are equally likely."
  budget := 2000000
  sample := .bits "01011100"

theorem oneAnswer : OneAnswer problem := .number fun _ _ h => h

end BetterBound.Problems.AddTwo
