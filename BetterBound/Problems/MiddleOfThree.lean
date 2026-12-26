import BetterBound.Entry
import BetterBound.Problems.MiddleOfThree.Reference

/-!
# Problem `middle-of-three`: which of three numbers is in the middle?

* **Distribution:** all 512 inputs are equally likely.
* **Reference program:** takes the smaller and the larger of two numbers, twice each
  (`MiddleOfThree/Reference.lean`).
-/

namespace BetterBound.Problems.MiddleOfThree

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Fin 512
  args x := args x
  Correct x d := Correct x d
  dist := uniform (Fin 512)

theorem oneAnswer : problem.OneAnswer := by
  rintro x _ _ ⟨m, rfl, hm⟩ ⟨n, rfl, hn⟩
  rw [hm.unique hn]

/-- A program can be run on every input, so its proof is one line. -/
theorem everyInput : listing.Covers problem where
  inputs := ⟨Equiv.refl _, fun x => ⟨(uniform_apply (Fin 512) x).trans (by rw [Fintype.card_fin]; rfl),
    rfl, ⟨_, rfl, middle_correct _ _ _⟩⟩⟩
  behaves _ := trivial

/-- The reference program's exact average. -/
theorem reference_certified : Certified problem reference 141 4 :=
  everyInput.certify (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "middle-of-three"
  title := "Which of three numbers is in the middle?"
  summary := "The program takes three whole numbers from 0 to 7. It returns the middle one: the \
    one that is second when the three are put in order. All 512 inputs are equally likely."
  budget := 2000000
  sample := [.int 4, .int 1, .int 6]

end BetterBound.Problems.MiddleOfThree
