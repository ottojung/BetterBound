import BetterBound.Certify
import BetterBound.Problems.LeapYear

/-! # `leap-year` on every input -/

namespace BetterBound.Problems.LeapYear

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 400) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, Data.says_bool decide_eq_true_iff⟩⟩
  behaves _ := trivial

end BetterBound.Problems.LeapYear
