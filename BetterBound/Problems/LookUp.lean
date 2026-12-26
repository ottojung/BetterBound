import BetterBound.Entry
import BetterBound.Problems.LookUp.Reference

/-!
# Problem `look-up`: is this number in a sorted list?

* **Distribution:** a list has n numbers with probability (1/1001) · (1000/1001)^n, 1,000
  on average. The number to look for and the numbers of the list are drawn from 0 to 1,023,
  all equally likely, and then the list is put in order.
* **Reference program:** looks at one place after another (`LookUp/Reference.lean`).
-/

namespace BetterBound.Problems.LookUp

/-- The number to look for, and a list of `n` numbers before it is put in order. -/
abbrev Search (n : ℕ) := Fin 1024 × List.Vector (Fin 1024) n

/-- The numbers of the list, the smallest first. -/
def ordered {n : ℕ} (l : List.Vector (Fin 1024) n) : List ℕ := (l.toList.map Fin.val).mergeSort

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ n, Search n
  args x := args x.2.1 (ordered x.2.2)
  Correct x := Correct x.2.1 (ordered x.2.2)
  dist := Sized.geomUniform Search 1000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 1000 := sizedBy_sized Search 1000

theorem ordered_length {n : ℕ} (l : List.Vector (Fin 1024) n) : (ordered l).length = n := by
  simp [ordered]

/-- The program's bound, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * round n + n.log2 + 9 =
    Lists.polyAt [9, 29] n + Lists.polyAt [1, 2] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, round, one_mul, add_zero]; ring

/-- The reference program takes at most 50,928 steps on average. -/
theorem reference_certified : Certified problem reference 50928 1 :=
  sizedBy.certify [9, 29] [1, 2] 1 0 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec _ x.2.1.isLt _).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [ordered_length, bound] at h2; exact h2⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "look-up"
  title := "Is this number in a sorted list?"
  summary := "The program takes a whole number and a vector of whole numbers in order, the \
    smallest first. All numbers are from 0 to 1,023. It returns #t if the number is in the \
    vector, and #f otherwise. Lists have 1,000 numbers on average: the length is n with \
    probability (1/1001) * (1000/1001)^n. The number to look for and the numbers of the list \
    are drawn from 0 to 1,023, all equally likely, and then the list is put in order."
  budget := 2000000
  sample := [.int 7, .nums [2, 7, 9]]

end BetterBound.Problems.LookUp
