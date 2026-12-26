import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.LeapYear.Reference

/-!
# Problem `leap-year`: is it a leap year?

* **Input:** a year from 1 to 400 in register 0. Every other register holds 0.
* **Correct answer:** register 0 holds 1 if it is a leap year (`Leap`), and 0 if not.
* **Distribution:** all 400 years are equally likely.
* **Reference program:** takes 4 away again and again (`LeapYear/Reference.lean`). It
  takes 187,600 steps on all 400 years together, so its score is 469, which is the
  starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.LeapYear

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Fin 400
  init x := init x.val
  Correct x s := Correct x.val s
  dist := uniform (Fin 400)
  sizeCap := 10240

/-- The checker can run a program on every input, so a program needs no proof of its
own. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 400) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, fun _ h => Datum.answers h⟩⟩
  behaves _ := trivial

/-- The reference program's certificate: its score is at most 187,600/400 = 469 = B₀. -/
theorem reference_certified : Certified problem reference 469 1 :=
  everyInput.certify reference 101 (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "leap-year"
  title := "Is it a leap year?"
  summary := "The program takes a year from 1 to 400 and returns 1 if it is a leap year, \
    and 0 if not. A leap year can be divided by 4; a year that can be divided \
    by 100 is one only if it can also be divided by 400. After 400 years the \
    calendar repeats, so these years stand for all. All 400 are equally \
    likely."
  budget := 2000000
  sample := .num 300

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.LeapYear
