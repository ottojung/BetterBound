import BetterBound.Problems.ThreeInARow
import BetterBound.Certify

/-! Does not compile: the program takes 31,738 steps on all 512 boards together, two more than this claims. -/

open BetterBound BetterBound.Problems BetterBound.Problems.ThreeInARow

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 512) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, Data.says_bool decide_eq_true_iff⟩⟩
  behaves _ := trivial

theorem certificate : Certified problem program 15868 256 :=
  everyInput.certify (by decide +kernel)

end Submission
