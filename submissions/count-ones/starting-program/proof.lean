import BetterBound.Problems.CountOnes
import BetterBound.Certify

/-! # The starting program for `count-ones`

It looks at one place after another and counts.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.CountOnes

namespace Submission

def program : Program := scheme_file! "program.scm"


/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 256) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, rfl⟩⟩
  behaves _ := trivial

/-- The program's exact average. -/
theorem certificate : Certified problem program 41009 256 :=
  everyInput.certify (by decide +kernel)

end Submission
