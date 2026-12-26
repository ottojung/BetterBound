import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.MiddleOfThree.Reference

/-!
# Problem `middle-of-three`: which of three numbers is in the middle?

* **Input:** three numbers from 0 to 7, three bits each, the lowest bit first, in a
  row of 9 bits that register 0 refers to. Every other register holds 0.
* **Correct answer:** register 0 holds the middle one (`middle`).
* **Distribution:** all 512 inputs are equally likely.
* **Reference program:** adds up the bits of each number and counts until it has met
  two of them (`MiddleOfThree/Reference.lean`). It takes 52,136 steps on all 512
  inputs together, so its score is 52,136/512 = 6,517/64, about 101.8, which is the
  starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.MiddleOfThree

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
    rfl, fun _ h => h⟩⟩
  behaves _ := trivial

/-- The reference program's certificate: its score is at most 52,136/512, which is
6,517/64 = B₀. -/
theorem reference_certified : Certified problem reference 6517 64 :=
  everyInput.certify reference 9 (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "middle-of-three"
  title := "Which of three numbers is in the middle?"
  summary := "The program takes a vector of 9 bits that holds three numbers from 0 to 7, \
    three bits each, the lowest bit first. It returns the middle one as a \
    number: the one that is second when the three are put in order. All 512 \
    inputs are equally likely."
  budget := 2000000
  sample := .bits "011100001"

theorem oneAnswer : OneAnswer problem := .number fun _ _ h => h

end BetterBound.Problems.MiddleOfThree
