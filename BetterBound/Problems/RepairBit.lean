import BetterBound.Entry
import BetterBound.Problems.RepairBit.Reference

/-!
# Problem `repair-bit`: what was sent, if one value may be wrong?

* **Distribution:** all 16 messages, each with one of the 7 values flipped or none, are equally
  likely: 128 inputs.
* **Reference program:** finds the groups with an odd number of `#t` and flips the value they
  point to (`RepairBit/Reference.lean`).
-/

namespace BetterBound.Problems.RepairBit

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 128
  args x := args x
  Correct x d := d = answer x
  dist := uniform (Fin 128)

theorem oneAnswer : problem.OneAnswer := fun _ _ _ h h' => h.trans h'.symm

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 128) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, rfl⟩⟩
  behaves _ := trivial

/-- The reference program's exact average. -/
theorem reference_certified : Certified problem reference 983 8 :=
  everyInput.certify (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "repair-bit"
  title := "What was the message before one bit flipped?"
  summary := "A message of 4 values, each #t or #f, is sent as 7 values, in places numbered 1 \
    to 7. The message is in places 3, 5, 6 and 7. The values in places 1, 2 and 4 are chosen \
    so that the number of #t is even in places 1, 3, 5, 7, in places 2, 3, 6, 7, and in \
    places 4, 5, 6, 7. On the way at most one of the 7 values flips. The program takes a \
    vector of the 7 values that arrive. It returns a vector of the 7 values that were sent, \
    which may be the input vector itself. This is the Hamming code from 1950. All 16 messages \
    and all 8 cases, one of the 7 values flipped or none, are equally likely."
  budget := 2000000
  sample := [.bits [true, true, true, false, false, true, false]]

end BetterBound.Problems.RepairBit
