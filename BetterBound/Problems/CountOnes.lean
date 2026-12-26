import BetterBound.Entry
import BetterBound.Problems.CountOnes.Reference

/-!
# Problem `count-ones`: how many of 8 values are `#t`?

* **Distribution:** all 256 vectors are equally likely.
* **Reference program:** looks at one place after another (`CountOnes/Reference.lean`).
-/

namespace BetterBound.Problems.CountOnes

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 256
  args x := args x
  Correct x d := d = answer x
  dist := uniform (Fin 256)

theorem oneAnswer : problem.OneAnswer := fun _ _ _ h h' => h.trans h'.symm

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 256) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, rfl⟩⟩
  behaves _ := trivial

/-- The reference program's exact average. -/
theorem reference_certified : Certified problem reference 41009 256 :=
  everyInput.certify (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "count-ones"
  title := "How many of 8 values are #t?"
  summary := "The program takes a vector of 8 values, each #t or #f, and returns how many \
    of them are #t. All 256 vectors are equally likely."
  budget := 2000000
  sample := [.bits [true, false, true, true, false, false, false, false]]

end BetterBound.Problems.CountOnes
