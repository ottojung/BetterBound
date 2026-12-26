import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.RepairBit.Reference

/-!
# Problem `repair-bit`: what was sent, if one bit may be wrong?

* **Input:** the 7 bits that arrive, in a row that register 0 refers to
  (`arrives`). Every other register holds 0.
* **Correct answer:** register 0 refers to a row of the 7 bits that were sent
  (`sent`).
* **Distribution:** all 16 messages, each with one of the 7 bits flipped or
  none, are equally likely: 128 inputs.
* **Reference program:** counts the 1s of the three groups and flips the bit
  they point to (`RepairBit/Reference.lean`). The kernel runs it on all 128
  inputs: it takes 10,184 steps in all, so its score is 10,184/128 = 1,273/16,
  about 79.6, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.RepairBit

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Fin 128
  init x := init x.val
  Correct x s := Correct x.val s
  dist := uniform (Fin 128)
  sizeCap := 10240

/-- The checker can run a program on every input, so a program needs no proof of its
own. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 128) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, fun _ h => h⟩⟩
  behaves _ := trivial

/-- The reference program's certificate: its score is at most 10,184/128, which is
1,273/16 = B₀. -/
theorem reference_certified : Certified problem reference 1273 16 :=
  everyInput.certify reference 1 (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "repair-bit"
  title := "What was the message before one bit flipped?"
  summary := "A message of 4 bits is sent as 7 bits, in places numbered 1 to 7. The \
    message is in places 3, 5, 6 and 7. The bits in places 1, 2 and 4 are chosen so \
    that the number of 1s is even in places 1, 3, 5, 7, in places 2, 3, 6, 7, and in \
    places 4, 5, 6, 7. On the way at most one of the 7 bits flips. The program takes a \
    vector of the 7 bits that arrive and returns a vector, which may be the input \
    vector itself, of the 7 bits that were sent. This is the Hamming code from 1950. \
    All 16 messages and all 8 cases, one of the 7 bits flipped or none, are equally \
    likely."
  budget := 2000000
  sample := .bits "1110010"

theorem oneAnswer : OneAnswer problem := .row fun _ _ h => h

end BetterBound.Problems.RepairBit
