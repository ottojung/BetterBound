import BetterBound.Entry
import BetterBound.Problems.LeapYear.Reference

/-!
# Problem `leap-year`: is it a leap year?

* **Distribution:** all 400 years are equally likely.
* **Reference program:** takes 100, then 20, then 4 away again and again
  (`LeapYear/Reference.lean`).
-/

namespace BetterBound.Problems.LeapYear

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 400
  args x := args x
  Correct x d := Correct x d
  dist := uniform (Fin 400)

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 400) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, Data.says_bool decide_eq_true_iff⟩⟩
  behaves _ := trivial

/-- The reference program's exact average. -/
theorem reference_certified : Certified problem reference 27421 200 :=
  everyInput.certify (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "leap-year"
  title := "Is it a leap year?"
  summary := "The program takes a year, a whole number from 1 to 400. It returns #t if it is a \
    leap year, and #f otherwise. A leap year can be divided by 4. A year that can be divided \
    by 100 is one only if it can also be divided by 400. After 400 years the calendar \
    repeats, so these years stand for all. All 400 are equally likely."
  budget := 2000000
  sample := [.int 300]

end BetterBound.Problems.LeapYear
