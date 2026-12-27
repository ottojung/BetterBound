import BetterBound.Problems.RepairBit
import BetterBound.Certify

/-! # The starting program for `repair-bit`

It finds the groups with an odd number of `#t`. Their first places are 1, 2 and 4, and they add
up to the place that was flipped. The program flips it back in the vector it was given.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.RepairBit

namespace Submission

def program : Program := scheme_file! "program.scm"


/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 128) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, rfl⟩⟩
  behaves _ := trivial

/-- The program's exact average. -/
theorem certificate : Certified problem program 983 8 :=
  everyInput.certify (by decide +kernel)

end Submission
