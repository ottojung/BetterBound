import BetterBound.Problems.Certify
import BetterBound.Problems.Palindrome.Reference

/-!
# Problem `palindrome`: does a row read the same from both ends?

* **Input:** a row of bits that register 0 refers to. Every other register
  holds 0.
* **Correct answer:** register 0 holds 1 if the row equals the same row read
  backwards, and 0 if not.
* **Distribution:** rows have 1,000 bits on average: the length is n with
  probability (1/1,001) · (1,000/1,001)^n, and all of one length are equally
  likely.
* **Size cap:** 10,240 bytes.
* **Reference program:** compares every bit with its partner from the other
  end, all the way (`Palindrome/Reference.lean`). It takes at most `9 n + 10`
  steps, so its score is at most 9,010, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.Palindrome

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := List Bool
  init := init
  Correct := Correct
  dist := Lists.geomUniform Bool 1000
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

/-- The reference program's certificate: its score is at most 9,010 = B₀. -/
theorem reference_certified : Certified problem reference 9010 1 :=
  sizedBy.certify_quadratic 0 9 10 one_pos reference_valid reference_size trivial
    fun x => by
      obtain ⟨f, h1, h2, h3⟩ := reference_spec x
      exact ⟨f, h1, by change _ ≤ _; dsimp only [size]; linarith, h3⟩

end BetterBound.Problems.Palindrome
