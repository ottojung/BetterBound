import BetterBound.Problems.Entry
import BetterBound.Expectations
import BetterBound.Problems.DivisibleByThree.Reference

/-!
# Problem `divisible-by-three`: is a number divisible by 3?

* **Input:** a whole number n, 0 or more, in register 0. Every other register
  holds 0, and there are no vectors.
* **Correct answer:** the machine halts with register 0 holding 1 if 3 divides
  n, and 0 if it does not.
* **Distribution:** numbers have mean 1,000: n has probability
  (1/1001) · (1000/1001)^n.
* **Reference program:** takes 3 away until the number is 0, 1 or 2
  (`DivisibleByThree/Reference.lean`). It takes at most `(7 n + 33) / 3` steps,
  so its score is at most 7,033/3, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.DivisibleByThree

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 1000
  sizeCap := 10240

/-- If every run halts correctly within `(a n + b) / d` steps, the program is
correct and its score is at most `(1000 a + b) / d`. This is the usual way to
certify a program for this problem. -/
theorem certify_of_linear (p : Scheme.Program) (a b d : ℕ) (hd : 0 < d) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ n, ∃ f, (run p.code f (init n)).status = .halted ∧
      d * (run p.code f (init n)).steps ≤ a * n + b ∧ Correct n (run p.code f (init n))) :
    Certified problem p (a * 1000 + b) d where
  valid := hvalid
  size := hsize
  correct := by
    intro n
    obtain ⟨f, hh, -, hc⟩ := h n
    exact ⟨_, final_eq hh, hc⟩
  behaves := trivial
  score := by
    refine le_trans (Problem.score_le_of_time_le problem p.code (fun n => time p.code (init n))
      (fun _ => le_rfl)) ?_
    refine Nats.expect_linear_le 1000 _ a b d (fun n => ?_) hd
    obtain ⟨f, hh, hs, -⟩ := h n
    rw [time_eq hh]
    exact_mod_cast hs

/-- The reference program's certificate: its score is at most 7,033/3 = B₀. -/
theorem reference_certified : Certified problem reference 7033 3 :=
  certify_of_linear reference 7 33 3 (by decide) (by decide +kernel) (by decide +kernel)
    reference_spec

/-- What the site says about the problem. -/
def entry : Entry where
  id := "divisible-by-three"
  title := "Is a number divisible by 3?"
  summary := "The program takes a whole number n, 0 or more, and returns 1 if 3 \
    divides n, and 0 if it does not. Numbers have mean 1,000: n has \
    probability (1/1001) * (1000/1001)^n."
  budget := 2000000
  sample := .num 12

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.DivisibleByThree
