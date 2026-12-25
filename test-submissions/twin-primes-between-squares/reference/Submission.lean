import BetterBound.Problems.TwinPrimes

/-! The reference program with its own bound: accepted, but it earns nothing,
because 33601428022680160900453 does not beat the record of 33601428022680160900453. -/

open BetterBound BetterBound.Problems.TwinPrimes

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 33601428022680160900453 1 := reference_certified

end BetterBoundSubmission
