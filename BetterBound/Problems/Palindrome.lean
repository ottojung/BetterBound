import BetterBound.Entry
import BetterBound.Problems.Palindrome.Reference

/-!
# Problem `palindrome`: does a vector read the same from both ends?

* **Distribution:** vectors have 1,000 cells on average, always an even number: 2n cells have
  probability (1/501) · (500/501)^n. Half of them are any vector of that length, all equally
  likely. The other half read the same from both ends: the first n cells are any cells, and the
  last n repeat them backwards.
* **Reference program:** compares every cell with its partner from the other end, all the way
  (`Palindrome/Reference.lean`).
-/

namespace BetterBound.Problems.Palindrome

/-- An input: 2n cells, and whether the last n are replaced by the first n backwards. -/
abbrev Draw (n : ℕ) := Bool × List.Vector Bool (2 * n)

/-- The cells of an input. -/
def row {n : ℕ} (x : Draw n) : List Bool :=
  if x.1 then x.2.toList.take n ++ (x.2.toList.take n).reverse else x.2.toList

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ n, Draw n
  args x := args (row x.2)
  Correct x := Correct (row x.2)
  dist := Sized.geomUniform Draw 500

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is: half the vector's length. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 500 := sizedBy_sized Draw 500

theorem row_length {n : ℕ} (x : Draw n) : (row x).length = 2 * n := by
  unfold row
  split
  · simp only [List.length_append, List.length_reverse, List.length_take, List.Vector.toList_length]
    omega
  · simp

/-- The program's bound, as polynomials in half the length and the length's logarithm. -/
theorem bound (n : ℕ) : 2 * n * round (2 * n) + 2 * (2 * n).log2 + 14 =
    Lists.polyAt [14, 60] n + Lists.polyAt [2, 6] n * (2 * n + 0).log2 := by
  simp only [Lists.polyAt, round, add_zero]; ring

/-- The reference program takes at most 62,900 steps on average. -/
theorem reference_certified : Certified problem reference 62900 1 :=
  sizedBy.certify [14, 60] [2, 6] 2 0 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec (row x.2)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [row_length, bound] at h2
      exact h2⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "palindrome"
  title := "Does a vector read the same both ways?"
  summary := "The program takes a vector of #t and #f. It returns #t if the vector equals \
    itself read backwards, and #f otherwise. The vector has 2n cells, where n has probability \
    (1/501) * (500/501)^n, so 1,000 cells on average. With probability 1/2 it is any vector \
    of that length, all equally likely. Otherwise its first n cells are any n cells, all \
    equally likely, and its last n cells repeat them backwards."
  budget := 2000000
  sample := [.bits [false, true, true, false]]

end BetterBound.Problems.Palindrome
