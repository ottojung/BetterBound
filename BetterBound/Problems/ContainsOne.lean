import BetterBound.Distributions
import BetterBound.Problems.ContainsOne.Reference

/-!
# Problem `contains-one-v3`: does a bit string contain a 1?

A toy problem that exercises the whole pipeline. Version 3 takes programs in a
subset of R5RS Scheme and counts with whole numbers, negative ones included.
Version 1 (`contains-one`) also took raw machine instructions, and version 2
(`contains-one-v2`) took an earlier Scheme-like language; both are closed.

* **Input:** a bit string, placed in a vector referred to by register 0. Every
  other register holds 0.
* **Correct answer:** the machine halts with register 0 holding the number 1 if
  some bit is 1, and 0 otherwise.
* **Distribution:** D₁ from the conformance cases. A string of length n has
  probability 1/2^(2n+1).
* **Size cap:** 10,240 bytes.
* **Reference program:** scans the cells one by one (`ContainsOne/Reference.lean`).
  It takes at most `6n + 8` steps on a string of length n, so its score is at
  most 14, which is the starting record B₀. That is 3 more than version 2's 11,
  because R5RS has every variable defined before use, and each of the three
  extra definitions is one step.
-/

open scoped ENNReal

namespace BetterBound.Problems.ContainsOne

open BetterBound

/-- The problem, version 3: submissions are programs in a subset of R5RS. -/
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

/-- The reference program's certificate: its score is at most 14 = B₀. -/
theorem reference_certified : Certified problem reference 14 1 :=
  certify_of_linear reference 6 8 (by decide +kernel) (by decide +kernel) reference_spec

end BetterBound.Problems.ContainsOne
