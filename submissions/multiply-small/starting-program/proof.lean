import BetterBound.Problems.MultiplySmall
import BetterBound.Certify

/-! # The starting program for `multiply-small`

It adds the first number as often as the second one says.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.MultiplySmall

namespace Submission

def program : Program := scheme_file! "program.scm"


/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 256) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, rfl⟩⟩
  behaves _ := trivial

/-- The program's exact average. -/
theorem certificate : Certified problem program 18089 128 :=
  everyInput.certify (by decide +kernel)

end Submission
