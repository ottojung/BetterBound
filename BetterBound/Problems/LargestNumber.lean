import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.LargestNumber.Reference

/-!
# Problem `largest-number`: what is the largest number of a list?

* **Input:** a list of numbers from 0 to 255, 8 binary digits each, the lowest
  first, one after another in a row that register 0 refers to. Every other
  register holds 0.
* **Correct answer:** register 0 holds the largest number, or 0 for an empty
  list (`largest`).
* **Distribution:** lists have 1,000 numbers on average: the length is n with
  probability (1/1,001) · (1,000/1,001)^n, and all of one length are equally
  likely.
* **Reference program:** reads every number and compares it with the largest
  so far by counting (`LargestNumber/Reference.lean`). It takes at most `1,098
  n + 30` steps, so its score is at most 1,098,030, which is the starting
  record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.LargestNumber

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

/-- The reference program's certificate: its score is at most 1,098,030 = B₀. -/
theorem reference_certified : Certified problem reference 1098030 1 :=
  sizedBy.certify_quadratic 0 1098 30 one_pos reference_valid reference_size
    trivial (Meets.one (fun x : List (Fin 256) => reference_spec (x.map Fin.val) (values_lt x))
      fun x : List (Fin 256) => le_of_eq (by simp only [size, List.length_map] <;> ring))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "largest-number"
  title := "What is the largest number in a list?"
  summary := "The program takes a vector holding a list of whole numbers from 0 to \
    255, one after another, 8 bits each with the least significant bit first. It \
    returns the largest one, or 0 for an empty list. Lists have 1,000 numbers on \
    average: the length is n with probability (1/1001) * (1000/1001)^n, and all of one \
    length are equally likely."
  budget := 2000000
  sample := .bits "00010011 11000000 10110010"

theorem oneAnswer : OneAnswer problem := .number fun _ _ h => h

end BetterBound.Problems.LargestNumber
