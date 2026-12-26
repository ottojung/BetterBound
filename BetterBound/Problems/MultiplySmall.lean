import BetterBound.Entry
import BetterBound.Problems.MultiplySmall.Reference

/-!
# Problem `multiply-small`: multiply two numbers from 0 to 15

* **Distribution:** all 256 pairs are equally likely.
* **Reference program:** adds the first number again and again
  (`MultiplySmall/Reference.lean`).
-/

namespace BetterBound.Problems.MultiplySmall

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
theorem reference_certified : Certified problem reference 18089 128 :=
  everyInput.certify (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "multiply-small"
  title := "Multiply two small numbers"
  summary := "The program takes two whole numbers from 0 to 15 and returns their product. All \
    256 pairs are equally likely."
  budget := 2000000
  sample := [.int 9, .int 4]

end BetterBound.Problems.MultiplySmall
