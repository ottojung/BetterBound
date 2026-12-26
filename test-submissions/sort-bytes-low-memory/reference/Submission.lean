import BetterBound.Problems.SortBytesLowMemory

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.SortBytesLowMemory

namespace BetterBoundSubmission

theorem certificate : Certified SortBytesLowMemory.problem SortBytes.reference 310155014 1 :=
  reference_certified

end BetterBoundSubmission
