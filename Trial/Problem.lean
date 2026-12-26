import BetterBound.Expectations
import Trial.Run
import Trial.Scheme

/-!
# Problems, scores and certificates
-/

open scoped ENNReal

namespace Steps

/-- A problem. -/
structure Problem where
  /-- The valid inputs. -/
  Input : Type
  /-- The values the program is called with, one for each of its parameters. -/
  args : Input → List Data
  /-- Whether an answer is right for an input. -/
  Correct : Input → Data → Prop
  /-- How likely each input is. -/
  dist : PMF Input
  /-- The most words a program may have. -/
  maxSize : ℕ := 1000

/-- The number of steps `p` takes on `args`, or `⊤` if it does not end well. -/
noncomputable def Program.time (p : Program) (args : List Data) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : p.Answers args fun _ k => k = n), (n : ℝ≥0∞)

/-- The average number of steps. -/
noncomputable def Problem.score (P : Problem) (p : Program) : ℝ≥0∞ :=
  ∑' x, P.dist x * p.time (P.args x)

/-- Everything a submission proves. -/
structure Certified (P : Problem) (p : Program) (num den : ℕ) : Prop where
  valid : p.valid = true
  size : p.size ≤ P.maxSize
  correct : ∀ x, p.Answers (P.args x) fun d _ => P.Correct x d
  score : P.score p ≤ (num : ℝ≥0∞) / den

theorem Program.Answers.mono {p : Program} {args} {Q Q' : Data → ℕ → Prop}
    (h : p.Answers args Q) (hq : ∀ d n, Q d n → Q' d n) : p.Answers args Q' :=
  Calls.mono h fun _ _ ⟨d, h1, h2⟩ => ⟨d, h1, hq _ _ h2⟩

/-- A right answer within `g x` steps on every input certifies the mean of `g`. -/
theorem Problem.certify (P : Problem) (p : Program) (g : P.Input → ℝ≥0∞) (num den : ℕ)
    (hvalid : p.valid = true) (hsize : p.size ≤ P.maxSize)
    (h : ∀ x, p.Answers (P.args x) fun d n => P.Correct x d ∧ (n : ℝ≥0∞) ≤ g x)
    (hg : ∑' x, P.dist x * g x ≤ (num : ℝ≥0∞) / den) : Certified P p num den where
  valid := hvalid
  size := hsize
  correct x := (h x).mono fun _ _ h => h.1
  score := by
    refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) hg
    gcongr
    obtain ⟨g', h1, h2, k, v, t, h3, d, h4, -, h5⟩ := h x
    exact le_trans (iInf₂_le t.steps ⟨g', h1, h2, k, v, t, h3, d, h4, rfl⟩) h5

/-- The mean of a fraction. -/
theorem Problem.mean_div (P : Problem) (g : P.Input → ℝ≥0∞) (d : ℝ≥0∞) :
    ∑' x, P.dist x * (g x / d) = (∑' x, P.dist x * g x) / d := by
  simp only [div_eq_mul_inv, ← mul_assoc]; exact ENNReal.tsum_mul_right

/-- `d` times the steps are at most `g`. -/
theorem le_div_of {n d g : ℕ} (hd : 0 < d) (h : d * n ≤ g) : (n : ℝ≥0∞) ≤ (g : ℝ≥0∞) / d := by
  rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hd.ne')) (.inl (ENNReal.natCast_ne_top d)),
    mul_comm]
  exact_mod_cast h

end Steps
