import BetterBound.Certify
import BetterBound.Problems.MiddleOfThree

/-! # `middle-of-three` on every input -/

namespace BetterBound.Problems.MiddleOfThree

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

end BetterBound.Problems.MiddleOfThree
