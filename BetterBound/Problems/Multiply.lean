import BetterBound.Problems.Entry
import BetterBound.Expectations
import BetterBound.Problems.Multiply.Reference

/-!
# Problem `multiply`: multiply two numbers

* **Input:** two numbers a and b with the same number w of binary digits: a row
  of 2w bits that register 0 refers to, a's digits then b's, least significant
  first. Every other register holds 0.
* **Correct answer:** register 0 holds the number a · b.
* **Distribution:** numbers have 100 digits on average. The number of digits is
  w with probability (1/101) · (100/101)^w, and all pairs of numbers with that
  many digits are equally likely.
* **Reference program:** school multiplication in binary
  (`Multiply/Reference.lean`). It takes at most `21 w² + 24 w + 20` steps. The
  mean of w is 100 and the mean of w² is 20,100, so its score is at most
  424,520, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.Multiply

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := List (Bool × Bool)
  init := init
  Correct := Correct
  dist := Lists.geomUniform (Bool × Bool) 100
  sizeCap := 10240

/-- If every run on numbers of w digits halts correctly within `a w² + b w + c`
steps, the program is correct and its score is at most `20,100 a + 100 b + c`. -/
theorem certify_of_quadratic (p : Scheme.Program) (a b c : ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x : List (Bool × Bool), ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ a * x.length * x.length + b * x.length + c ∧
      Correct x (run p.code f (init x))) :
    Certified problem p (20100 * a + 100 * b + c) 1 := by
  refine certify_of_bound problem p
    (fun x => (a : ℝ≥0∞) * (x : List (Bool × Bool)).length * x.length + b * x.length + c) _ 1
    hvalid hsize trivial (fun x => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h x
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    refine le_trans (Lists.expect_quadratic_le (Bool × Bool) 100 _ a b c (fun _ => le_rfl))
      (le_of_eq ?_)
    push_cast; ring

/-- The reference program's certificate: its score is at most 424,520 = B₀. -/
theorem reference_certified : Certified problem reference 424520 1 :=
  certify_of_quadratic reference 21 24 20 reference_valid reference_size reference_spec

/-- What the site says about the problem. -/
def entry : Entry where
  id := "multiply"
  title := "Multiply two numbers"
  summary := "The program takes a vector holding two whole numbers a and b with the \
    same number w of binary digits: a's digits, then b's digits, each least \
    significant first. It returns the number a * b. The number of digits is \
    w with probability (1/101) * (100/101)^w, so 100 digits on average, and \
    all pairs of numbers with w digits are equally likely."
  budget := 2000000
  sample := .bits "011101"

theorem oneAnswer : OneAnswer problem := .number fun _ _ h => h

end BetterBound.Problems.Multiply
