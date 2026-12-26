import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.LookUp.Reference

/-!
# Problem `look-up`: is this number in a sorted list?

* **Input:** a number to look for, then a list of numbers in order, smallest
  first. All are from 0 to 1,023, 10 binary digits each, the lowest first, one
  after another in a row that register 0 refers to. Every other register holds
  0.
* **Correct answer:** register 0 holds 1 if the number is in the list, and 0
  if not.
* **Distribution:** lists have 1,000 numbers on average: the length is n with
  probability (1/1,001) · (1,000/1,001)^n. The number to look for and the
  numbers of the list are drawn from 0 to 1,023 with equal chances, and then
  the list is put in order (`ordered`).
* **Reference program:** compares the number with every number of the list
  (`LookUp/Reference.lean`). It takes at most `87 n + 125` steps, so its score
  is at most 87,125, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.LookUp

open BetterBound

/-- An input with a list of `n` numbers: the number to look for, and the list
before it is put in order. -/
abbrev Search (n : ℕ) := Fin 1024 × List.Vector (Fin 1024) n

/-- The numbers of the list before it is put in order. -/
def values {n : ℕ} (x : Search n) : List ℕ := x.2.toList.map Fin.val

theorem values_lt {n : ℕ} (x : Search n) : ∀ m ∈ values x, m < 1024 := by
  intro m hm
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  exact i.isLt

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Σ n, Search n
  init x := init x.2.1.val (values x.2)
  Correct x s := Correct x.2.1.val (values x.2) s
  dist := Sized.geomUniform Search 1000
  sizeCap := 10240

/-- The size of an input, which decides how likely it is: the list's length. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 1000 := sizedBy_sized Search 1000

/-- The reference program's certificate: its score is at most 87,125 = B₀. -/
theorem reference_certified : Certified problem reference 87125 1 :=
  sizedBy.certify_quadratic 0 87 125 one_pos reference_valid reference_size trivial
    (Meets.one (fun x : (Σ n, Search n) =>
        reference_spec x.2.1.val (values x.2) x.2.1.isLt (values_lt x.2))
      fun x : (Σ n, Search n) => le_of_eq (by
        simp only [size, values, List.length_map, List.Vector.toList_length]; ring))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "look-up"
  title := "Is this number in a sorted list?"
  summary := "The program takes a number and a list of numbers that is already in \
    order, smallest first, and returns 1 if the number is in the list, and 0 \
    otherwise. All numbers are from 0 to 1,023. The input is a vector of bits: the \
    number to look for, then the numbers of the list, 10 bits each with the least \
    significant bit first. Lists have 1,000 numbers on average: the length is n with \
    probability (1/1001) * (1000/1001)^n. The number to look for and the numbers of \
    the list are drawn from 0 to 1,023, all equally likely, and then the list is put \
    in order."
  budget := 2000000
  sample := .bits "10100000 00010000 00001010 00000010 01000000"

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.LookUp
