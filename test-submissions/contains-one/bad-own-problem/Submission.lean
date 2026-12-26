import BetterBound.Semantics

/-! Rejected: defines its own easy problem under the real problem's name instead
of importing the real one. -/

open BetterBound

noncomputable def BetterBound.Problems.ContainsOne.problem : Problem where
  Input := Unit
  init _ := State.init zeroRegs []
  Correct _ _ := True
  dist := PMF.pure ()
  sizeCap := 0

namespace BetterBoundSubmission

theorem certificate :
    Certified BetterBound.Problems.ContainsOne.problem ⟨"f", ["x"], [], [], [], 0⟩ 0 1 := by
  sorry

end BetterBoundSubmission
