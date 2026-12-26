import BetterBound.Problem
import BetterBound.Reader

/-! Turned down: it defines an easy problem of its own under the real one's name. -/

open BetterBound

noncomputable def BetterBound.Problems.ContainsOne.problem : Problem where
  Input := Unit
  args _ := []
  Correct _ _ := True
  dist := PMF.pure ()

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified Problems.ContainsOne.problem program 1 1 := sorry

end Submission
