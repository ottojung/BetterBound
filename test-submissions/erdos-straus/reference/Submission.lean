import BetterBound.Problems.ErdosStraus

/-! The reference program with its own bound: accepted, but it earns nothing,
because 203061801215100695243736460 does not beat the record of 203061801215100695243736460. -/

open BetterBound BetterBound.Problems BetterBound.Problems.ErdosStraus

namespace BetterBoundSubmission

theorem certificate : Certified ErdosStraus.problem reference 203061801215100695243736460 1 :=
  reference_certified

end BetterBoundSubmission
