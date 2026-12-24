import BetterBound.Problems.SortBytesLowMemory

/-! The reference program with its own bound, memory limit included: accepted,
but it earns nothing, because 310155014 does not beat the record of 310155014. -/

open BetterBound BetterBound.Problems BetterBound.Problems.SortBytes

namespace BetterBoundSubmission

theorem certificate : Certified SortBytesLowMemory.problem reference 310155014 1 :=
  SortBytesLowMemory.reference_certified

end BetterBoundSubmission
