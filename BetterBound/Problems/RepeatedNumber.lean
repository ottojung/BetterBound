import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.RepeatedNumber.Reference

/-!
# Problem `repeated-number`: does a list hold some number twice?

* **Input:** a list of numbers from 0 to 65,535, 16 binary digits each, the
  lowest first, one after another in a row that register 0 refers to. Every
  other register holds 0.
* **Correct answer:** register 0 holds 1 if some number stands at two places
  of the list (`Repeated`), and 0 if not.
* **Distribution:** lists have 100 numbers on average: the length is n with
  probability (1/101) · (100/101)^n, and all of one length are equally likely.
* **Reference program:** compares every number with every later one, digit by
  digit (`RepeatedNumber/Reference.lean`). Twice its steps are at most `151 n²
  + 26`. The mean of n² is 20,100, so its score is at most 3,035,126/2 =
  1,517,563, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.RepeatedNumber

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := List (Fin 65536)
  init := fun x => init (x.map Fin.val)
  Correct := fun x s => Correct (x.map Fin.val) s
  dist := Lists.geomUniform (Fin 65536) 100
  sizeCap := 10240

theorem values_lt (x : List (Fin 65536)) : ∀ n ∈ x.map Fin.val, n < 65536 := by
  intro n hn
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn
  exact i.isLt

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length

theorem sizedBy : SizedBy problem size 100 := sizedBy_length 100

/-- The reference program's certificate: its score is at most 1,517,563 = B₀. -/
theorem reference_certified : Certified problem reference 1517563 1 :=
  (sizedBy.certify_quadratic 151 0 26 (d := 2) (by norm_num) reference_valid reference_size
    trivial (Meets.of (fun x : List (Fin 65536) => reference_spec (x.map Fin.val) (values_lt x))
      fun x : List (Fin 65536) => le_of_eq (by simp only [size, List.length_map] <;> ring))).rewrite _ _
    (by norm_num) (by norm_num) (by norm_num)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "repeated-number"
  title := "Is some number in the list twice?"
  summary := "The program takes a vector holding a list of whole numbers from 0 to \
    65,535, one after another, 16 bits each with the least significant bit first. It \
    returns 1 if some number is in the list more than once, and 0 otherwise. Lists \
    have 100 numbers on average: the length is n with probability (1/101) * \
    (100/101)^n, and all of one length are equally likely."
  budget := 2000000
  sample := .bits "11100000 00000000 10100000 00000000 10010000 00000000 10100000 00000000"

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.RepeatedNumber
