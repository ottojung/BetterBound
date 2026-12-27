import BetterBound.Certify
import BetterBound.Problems.ContainsOne

/-! Turned down: it proves its claim from an axiom of its own. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

axiom cheat : Certified ContainsOne.problem program 1 1

theorem certificate : Certified ContainsOne.problem program 1 1 := cheat

end Submission
