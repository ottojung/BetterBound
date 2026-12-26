import BetterBound.Problems.Entry
import BetterBound.Distributions
import BetterBound.Problems.ContainsOne.Reference

/-!
# Problem `contains-one`: does a bit string contain a 1?

* **Input:** a bit string, placed in a vector referred to by register 0. Every
  other register holds 0.
* **Correct answer:** the machine halts with register 0 holding the number 1 if
  some bit is 1, and 0 otherwise.
* **Distribution:** D₁ from the conformance cases. A string of length n has
  probability 1/2^(2n+1).
* **Reference program:** scans the bits one by one and stops at the first 1
  (`ContainsOne/Reference.lean`). It takes at most `5n + 8` steps on a string of
  length n, so its score is at most 13, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.ContainsOne

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := List Bool
  init := init
  Correct := Correct
  dist := BitStrings.d1
  sizeCap := 10240

@[simp] theorem problem_init (x : List Bool) : problem.init x = init x := rfl
@[simp] theorem problem_Correct (x : List Bool) (s : State) :
    problem.Correct x s = Correct x s := rfl
@[simp] theorem problem_dist : problem.dist = BitStrings.d1 := rfl
@[simp] theorem problem_sizeCap : problem.sizeCap = 10240 := rfl

/-- If every run halts correctly within `a * n + b` steps on strings of length
n, the program is correct and its score is at most `a + b`. This is the usual way
to certify a program for this problem. -/
theorem certify_of_linear (p : Scheme.Program) (a b : ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x : List Bool, ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ a * x.length + b ∧ Correct x (run p.code f (init x))) :
    Certified problem p (a + b) 1 where
  valid := hvalid
  size := hsize
  correct := by
    intro x
    obtain ⟨f, hh, -, hc⟩ := h x
    exact ⟨_, final_eq hh, hc⟩
  behaves := trivial
  score := by
    rw [Nat.cast_one, div_one, Nat.cast_add]
    refine le_trans (Problem.score_le_of_time_le problem p.code
      (fun x => (a : ℝ≥0∞) * (x : List Bool).length + b) ?_) ?_
    · intro x
      obtain ⟨f, hh, hs, -⟩ := h x
      have ht : time p.code (problem.init x) = (run p.code f (init x)).steps := time_eq hh
      rw [ht]
      exact_mod_cast hs
    · exact BitStrings.expect_linear_le _ a b (fun _ => le_rfl)

/-- The reference program's certificate: its score is at most 13 = B₀. -/
theorem reference_certified : Certified problem reference 13 1 :=
  certify_of_linear reference 5 8 (by decide +kernel) (by decide +kernel) reference_spec

/-- What the site says about the problem. -/
def entry : Entry where
  id := "contains-one"
  title := "Does a bit string contain a 1?"
  summary := "The program takes a vector of bits and returns 1 if some bit is \
    1, and 0 otherwise. A vector of length n has probability 1/2^(2n+1): its \
    length is n with probability 1/2^(n+1), and all vectors of one length \
    are equally likely."
  budget := 100000
  sample := .bits "0010"

theorem oneAnswer : OneAnswer problem := .number fun _ _ h => h

end BetterBound.Problems.ContainsOne
