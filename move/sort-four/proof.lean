import BetterBound.Problems.SortFour
import BetterBound.Certify

/-! # The starting program for `sort-four`

Bubble sort: it puts neighbours in order six times, which brings the largest number to the end,
then the second largest, then the third. It never stops early.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.SortFour

namespace Submission

def program : Program := scheme_file! "program.scm"


/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 256) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, inOrder_correct _ (Fin.isLt x)⟩⟩
  behaves _ := trivial

/-- The program's exact average. -/
theorem certificate : Certified problem program 185 2 :=
  everyInput.certify (by decide +kernel)

end Submission
