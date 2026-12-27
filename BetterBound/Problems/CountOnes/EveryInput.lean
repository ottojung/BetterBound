import BetterBound.Certify
import BetterBound.Problems.CountOnes

/-! # `count-ones` on every input -/

namespace BetterBound.Problems.CountOnes

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 256) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, rfl⟩⟩
  behaves _ := trivial

end BetterBound.Problems.CountOnes
