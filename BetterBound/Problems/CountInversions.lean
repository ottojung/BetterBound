import BetterBound.Problems.Entry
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
  sizedBy.certify_quadratic 549 0 35 one_pos reference_valid reference_size
    trivial (Meets.one (fun x : List (Fin 256) => reference_spec (x.map Fin.val) (values_lt x))
      fun x : List (Fin 256) => le_of_eq (by simp only [size, List.length_map] <;> ring))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "count-inversions"
  title := "How far is a list from being in order?"
  summary := "The program takes a vector holding a list of whole numbers from 0 to \
    255, one after another, 8 bits each with the least significant bit first. It \
    returns the number of pairs of places in the list where the earlier number is \
    larger than the later one. Lists have 1,000 numbers on average: the length is n \
    with probability (1/1001) * (1000/1001)^n, and all of one length are equally \
    likely."
  budget := 2000000
  sample := .bits "10100000 01000000 00100000 10000000"

theorem oneAnswer : OneAnswer problem := .number fun _ _ h => h

end BetterBound.Problems.CountInversions
