import BetterBound.Problems.Entry
import BetterBound.Expectations
import BetterBound.Problems.FindWord.Reference

/-!
# Problem `find-word`: does a word appear in a text?

* **Input:** a word of 16 bits and a text of bits, one after the other in a row
  that register 0 refers to. Every other register holds 0.
* **Correct answer:** register 0 holds 1 if the word appears in the text as 16
  bits in a row, and 0 if it does not.
* **Distribution:** texts have 1,000 bits on average. The text's length is n
  with probability (1/1001) · (1000/1001)^n, and all words and texts of that
  length are equally likely.
* **Reference program:** tries every position and compares all 16 bits there
  (`FindWord/Reference.lean`). It takes at most `170 n + 182` steps, so its
  score is at most 170,182, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.FindWord

open BetterBound

/-- An input of size n: the 16 bits of the word and the n bits of the text. -/
abbrev Bits (n : ℕ) := List.Vector Bool (16 + n)

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Σ n, Bits n
  init x := init (x.2.toList.take 16) (x.2.toList.drop 16)
  Correct x s := Correct (x.2.toList.take 16) (x.2.toList.drop 16) s
  dist := Sized.geomUniform Bits 1000
  sizeCap := 10240

/-- If every run on a text of n bits halts correctly within `a n + b` steps, the
program is correct and its score is at most `1,000 a + b`. -/
theorem certify_of_linear (p : Scheme.Program) (a b : ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ word text : List Bool, word.length = 16 → ∃ f,
      (run p.code f (init word text)).status = .halted ∧
      (run p.code f (init word text)).steps ≤ a * text.length + b ∧
      Correct word text (run p.code f (init word text))) :
    Certified problem p (1000 * a + b) 1 := by
  refine certify_of_bound problem p (fun x => (a : ℝ≥0∞) * x.1 + b) _ 1
    hvalid hsize trivial (fun x => ?_) ?_
  · have hw : (x.2.toList.take 16).length = 16 := by simp
    have ht : (x.2.toList.drop 16).length = x.1 := by simp
    obtain ⟨f, hh, hs, hc⟩ := h _ _ hw
    rw [ht] at hs
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    refine le_trans (Sized.expect_le Bits 1000 _ (fun n => (a : ℝ≥0∞) * n + b) fun _ => le_rfl)
      (le_of_eq ?_)
    have := Lists.expect_poly 1000 0 a b
    simp only [Nat.cast_zero, zero_mul, zero_add] at this
    rw [this]
    push_cast; ring

/-- The reference program's certificate: its score is at most 170,182 = B₀. -/
theorem reference_certified : Certified problem reference 170182 1 :=
  certify_of_linear reference 170 182 reference_valid reference_size reference_spec

/-- What the site says about the problem. -/
def entry : Entry where
  id := "find-word"
  title := "Does a word appear in a text?"
  summary := "The program takes a vector holding a word of 16 bits, then a text of \
    bits, and returns 1 if the word appears in the text as 16 bits in a row, \
    and 0 if it does not. Texts have 1,000 bits on average: the length is n \
    with probability (1/1001) * (1000/1001)^n, and all words and texts of \
    that length are equally likely."
  budget := 2000000
  sample := .bits "11010000 00000000 01111010 00000000 0000"

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.FindWord
