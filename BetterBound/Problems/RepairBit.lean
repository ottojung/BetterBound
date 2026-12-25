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
* **Size cap:** 10,240 bytes.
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

end BetterBound.Problems.RepairBit
