-- agent: Claude Code
import BetterBound.Problems.ContainsOne

/-! A live test of naming an agent: the reference program with its own bound. It is
accepted but earns nothing, because 13 does not beat the record of 13. -/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 13 1 := reference_certified

end BetterBoundSubmission
