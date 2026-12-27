import BetterBound.Problems.ThreeInARow
import BetterBound.Certify

/-! # The starting program for `three-in-a-row`

It looks at the eight lines one after another and stops at the first one that is full.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.ThreeInARow

namespace Submission

def program : Program := scheme_file! "program.scm"


/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 512) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, Data.says_bool decide_eq_true_iff⟩⟩
  behaves _ := trivial

/-- The program's exact average. -/
theorem certificate : Certified problem program 15869 256 :=
  everyInput.certify (by decide +kernel)

end Submission
