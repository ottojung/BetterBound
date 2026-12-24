import BetterBound.Problems.Certify
import BetterBound.Problems.CountInversions.Reference

/-!
# Problem `count-inversions`: how far is a list from being in order?

* **Input:** a list of numbers from 0 to 255, 8 binary digits each, the lowest
  first, one after another in a row that register 0 refers to. Every other
  register holds 0.
* **Correct answer:** register 0 holds the number of pairs in which the larger
  number stands before the smaller one (`inversions`).
* **Distribution:** lists have 1,000 numbers on average: the length is n with
  probability (1/1,001) · (1,000/1,001)^n, and all of one length are equally
  likely.
* **Size cap:** 10,240 bytes.
* **Reference program:** compares every number with every later one
  (`CountInversions/Reference.lean`). It takes at most `549 n² + 35` steps.
  The mean of n² is 2,001,000, so its score is at most 1,098,549,035, which is
  the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.CountInversions

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := List (Fin 256)
  init := fun x => init (x.map Fin.val)
  Correct := fun x s => Correct (x.map Fin.val) s
  dist := Lists.geomUniform (Fin 256) 1000
  sizeCap := 10240

theorem values_lt (x : List (Fin 256)) : ∀ n ∈ x.map Fin.val, n < 256 := by
  intro n hn
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn
  exact i.isLt

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

/-- The reference program's certificate: its score is at most 1,098,549,035 = B₀. -/
theorem reference_certified : Certified problem reference 1098549035 1 :=
  sizedBy.certify_quadratic 549 0 35 one_pos reference_valid reference_size trivial
    fun x => by
      obtain ⟨f, h1, h2, h3⟩ := reference_spec (x.map Fin.val) (values_lt x)
      rw [List.length_map] at h2
      exact ⟨f, h1, by change _ ≤ _; dsimp only [size]; linarith, h3⟩

end BetterBound.Problems.CountInversions
