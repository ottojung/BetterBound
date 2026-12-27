import BetterBound.Problems.MiddleOfThree
import BetterBound.Certify

/-! # The starting program for `middle-of-three`

The middle number is the larger of two: the smaller one of the first two, and the smaller one of
the third and the larger of the first two.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.MiddleOfThree

namespace Submission

def program : Program := scheme_file! "program.scm"


theorem middle_correct (a b c : Nat) : Middle a b c (middle a b c) := by
  refine ⟨min (min a b) c, max (max a b) c, List.perm_iff_count.mpr fun n => ?_, ?_, ?_⟩ <;>
    unfold middle
  · grind
  · omega
  · omega

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 512) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, ⟨_, rfl, middle_correct _ _ _⟩⟩⟩
  behaves _ := trivial

/-- The program's exact average. -/
theorem certificate : Certified problem program 141 4 :=
  everyInput.certify (by decide +kernel)

end Submission
