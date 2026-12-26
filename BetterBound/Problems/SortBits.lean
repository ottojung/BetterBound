import BetterBound.Problems.Entry
import BetterBound.Expectations
import BetterBound.Problems.SortBits.Reference

/-!
# Problem `sort-bits`: put a row of 0s and 1s in order

* **Input:** a row of bits, in a vector referred to by register 0. Every other
  register holds 0.
* **Correct answer:** register 0 refers to a row holding the same digits, all
  the 0s first and then all the 1s.
* **Distribution:** rows have 1,000 digits on average. The length is n with
  probability (1/1001) · (1000/1001)^n, and all rows of one length are equally
  likely.
* **Reference program:** bubble sort, in place (`SortBits/Reference.lean`). It
  takes at most `5 n² + n + 9` steps on n digits. The mean of n is 1,000 and the
  mean of n² is 2,001,000, so its score is at most 10,006,009, which is the
  starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.SortBits

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := List Bool
  init := init
  Correct := Correct
  dist := Lists.geomUniform Bool 1000
  sizeCap := 10240

/-- If every run on n digits halts correctly within `a n² + b n + c` steps, the
program is correct and its score is at most `2,001,000 a + 1,000 b + c`. -/
theorem certify_of_quadratic (p : Scheme.Program) (a b c : ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x : List Bool, ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ a * x.length * x.length + b * x.length + c ∧
      Correct x (run p.code f (init x))) :
    Certified problem p (2001000 * a + 1000 * b + c) 1 := by
  refine certify_of_bound problem p
    (fun x => (a : ℝ≥0∞) * (x : List Bool).length * x.length + b * x.length + c) _ 1
    hvalid hsize trivial (fun x => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h x
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    refine le_trans (Lists.expect_quadratic_le Bool 1000 _ a b c (fun _ => le_rfl)) (le_of_eq ?_)
    push_cast; ring

/-- The reference program's certificate: its score is at most 10,006,009 = B₀. -/
theorem reference_certified : Certified problem reference 10006009 1 :=
  certify_of_quadratic reference 5 1 9 reference_valid reference_size reference_spec

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-bits"
  title := "Put a row of 0s and 1s in order"
  summary := "The program takes a vector of bits and returns a vector holding the same \
    bits in order: all the 0s, then all the 1s. It may return the input \
    vector itself. Rows have 1,000 bits on average: the length is n with \
    probability (1/1001) * (1000/1001)^n, and every row of that length is \
    equally likely."
  budget := 2000000
  sample := .bits "10100"

theorem oneAnswer : OneAnswer problem := .row fun _ _ h => h

end BetterBound.Problems.SortBits
