import BetterBound.Problems.LeapYear
import BetterBound.Certify

/-! # The starting program for `leap-year`

It takes 100 away from the year until less than 100 is left. If that is 0, only the year 400 is
a leap year. If not, it takes 20 away and then 4 away in the same way, and sees whether 0 is left.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.LeapYear

namespace Submission

def program : Program := scheme_file! "program.scm"


/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 400) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, Data.says_bool decide_eq_true_iff⟩⟩
  behaves _ := trivial

/-- The program's exact average. -/
theorem certificate : Certified problem program 27421 200 :=
  everyInput.certify (by decide +kernel)

end Submission
