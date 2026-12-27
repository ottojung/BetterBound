import BetterBound.Certify
import BetterBound.Problems.SortFour

/-! # `sort-four` on every input -/

namespace BetterBound.Problems.SortFour

theorem inOrder_correct (x : Nat) (hx : x < 256) : Correct x (.nums (inOrder (nums x))) := by
  have h : ∀ x < 256, (inOrder (nums x)).Perm (nums x) ∧ (inOrder (nums x)).Pairwise (· ≤ ·) := by
    decide +kernel
  exact ⟨_, rfl, h x hx⟩

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 256) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, inOrder_correct _ (Fin.isLt x)⟩⟩
  behaves _ := trivial

end BetterBound.Problems.SortFour
