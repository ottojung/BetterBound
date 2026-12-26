import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.Palindrome.Reference

/-!
# Problem `palindrome`: does a row read the same from both ends?

* **Input:** a row of bits that register 0 refers to. Every other register
  holds 0.
* **Correct answer:** register 0 holds 1 if the row equals the same row read
  backwards, and 0 if not.
* **Distribution:** rows have 1,000 bits on average, always an even number: 2
  n bits have probability (1/501) · (500/501)^n. Half of them are any row of
  that length, all equally likely. The other half read the same from both
  ends: the first n bits are any bits, and the last n repeat them backwards.
* **Reference program:** compares every bit with its partner from the other
  end, all the way (`Palindrome/Reference.lean`). It takes at most `9 · 2 n +
  10` steps, so its score is at most 9,010, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.Palindrome

open BetterBound

/-- An input: 2 n bits, and whether the last n are replaced by the first n
backwards. -/
abbrev Draw (n : ℕ) := Bool × List.Vector Bool (2 * n)

/-- The row of an input. -/
def row {n : ℕ} (x : Draw n) : List Bool :=
  if x.1 then x.2.toList.take n ++ (x.2.toList.take n).reverse else x.2.toList

theorem row_length {n : ℕ} (x : Draw n) : (row x).length = 2 * n := by
  unfold row
  split
  · simp only [List.length_append, List.length_reverse, List.length_take, List.Vector.toList_length]
    omega
  · simp

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Σ n, Draw n
  init x := init (row x.2)
  Correct x s := Correct (row x.2) s
  dist := Sized.geomUniform Draw 500
  sizeCap := 10240

/-- The size of an input, which decides how likely it is: half the row's length. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 500 := sizedBy_sized Draw 500

/-- The reference program's certificate: its score is at most 9,010 = B₀. -/
theorem reference_certified : Certified problem reference 9010 1 :=
  sizedBy.certify_quadratic 0 18 10 one_pos reference_valid reference_size trivial
    (Meets.one (fun x : (Σ n, Draw n) => reference_spec (row x.2))
      fun x : (Σ n, Draw n) => le_of_eq (by simp only [size, row_length]; ring))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "palindrome"
  title := "Does a row read the same both ways?"
  summary := "The program takes a vector of bits and returns 1 if it equals itself \
    read backwards, and 0 otherwise. The vector has 2n bits, where n has probability \
    (1/501) * (500/501)^n, so 1,000 bits on average. With probability 1/2 it is any \
    vector of that length, all equally likely. Otherwise its first n bits are any n \
    bits, all equally likely, and its last n bits repeat them backwards."
  budget := 2000000
  sample := .bits "0110"

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.Palindrome
