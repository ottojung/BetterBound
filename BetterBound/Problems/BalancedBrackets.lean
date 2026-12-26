import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.BalancedBrackets.Reference

/-!
# Problem `balanced-brackets`: does every bracket have its partner?

* **Input:** a row of brackets that register 0 refers to, 1 for "(" and 0 for
  ")". Every other register holds 0.
* **Correct answer:** register 0 holds 1 if the row is balanced (`Balanced`),
  and 0 if not.
* **Distribution:** rows have 1,000 brackets on average: the length is n with
  probability (1/1,001) · (1,000/1,001)^n, and all of one length are equally
  likely.
* **Reference program:** counts the open brackets along the whole row
  (`BalancedBrackets/Reference.lean`). It takes at most `9 n + 13` steps, so
  its score is at most 9,013, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.BalancedBrackets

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

/-- The reference program's certificate: its score is at most 9,013 = B₀. -/
theorem reference_certified : Certified problem reference 9013 1 :=
  sizedBy.certify_quadratic 0 9 13 one_pos reference_valid reference_size
    trivial (Meets.one (fun x : List Bool => reference_spec x)
      fun x : List Bool => le_of_eq (by simp only [size] <;> ring))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "balanced-brackets"
  title := "Are the brackets balanced?"
  summary := "The program takes a vector of bits that stands for a row of brackets, 1 \
    for ( and 0 for ). It returns 1 if the row is balanced, so that every bracket has \
    its partner, as in (()()), and 0 otherwise. The empty row is balanced. Rows have \
    1,000 brackets on average: the length is n with probability (1/1001) * \
    (1000/1001)^n, and all of one length are equally likely."
  budget := 2000000
  sample := .bits "110100"

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.BalancedBrackets
