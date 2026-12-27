import BetterBound.Certify
import BetterBound.Problems.ThreeInARow

/-! # `three-in-a-row` on every input -/

namespace BetterBound.Problems.ThreeInARow

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 512) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, Data.says_bool decide_eq_true_iff⟩⟩
  behaves _ := trivial

end BetterBound.Problems.ThreeInARow
