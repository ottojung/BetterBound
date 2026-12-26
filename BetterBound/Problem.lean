import BetterBound.Behaves
import BetterBound.Data
import BetterBound.Expectations

/-!
# Problems, scores and certificates

* A `Problem` fixes its valid inputs, the values the program is called with, which answers
  are right, and how likely each input is.
* `Problem.score` is the average number of steps, a sum in `ℝ≥0∞` over all inputs.
* `Certified P p num den` is everything a submission proves about its program `p`: it keeps
  the rules of the language, it is not too long, it gives a right answer on every valid
  input, it does what else the problem asks, and its score is at most `num / den`.
-/

open scoped ENNReal

namespace BetterBound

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
  /-- The most words a program may have (`Program.size`). -/
  maxSize : ℕ := 1000
  /-- What else the problem asks of a program (`BetterBound.Behaves`). Most ask nothing. -/
  Behaves : Program → Prop := fun _ => True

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
  behaves : P.Behaves p
  correct : ∀ x, p.Answers (P.args x) fun d _ => P.Correct x d
  score : P.score p ≤ (num : ℝ≥0∞) / den

/-- Every input has only one right answer. -/
def Problem.OneAnswer (P : Problem) : Prop := ∀ x d e, P.Correct x d → P.Correct x e → d = e

/-- The program `j`, called with an input and an answer to it, says `#t` exactly if the
answer is right. -/
def Problem.Judges (P : Problem) (j : Program) : Prop :=
  ∀ x d, (j.Answers (P.args x ++ [d]) fun e _ => e = .bool true) ↔ P.Correct x d

theorem Program.Answers.mono {p : Program} {args} {Q Q' : Data → ℕ → Prop}
    (h : p.Answers args Q) (hq : ∀ d n, Q d n → Q' d n) : p.Answers args Q' :=
  Calls.mono h fun _ _ ⟨d, h1, h2⟩ => ⟨d, h1, hq _ _ h2⟩

/-- A right answer within `g x` steps on every input certifies the mean of `g`. -/
theorem Problem.certify (P : Problem) (p : Program) (g : P.Input → ℝ≥0∞) (num den : ℕ)
    (hvalid : p.valid = true) (hsize : p.size ≤ P.maxSize) (hbeh : P.Behaves p)
    (h : ∀ x, p.Answers (P.args x) fun d n => P.Correct x d ∧ (n : ℝ≥0∞) ≤ g x)
    (hg : ∑' x, P.dist x * g x ≤ (num : ℝ≥0∞) / den) : Certified P p num den where
  valid := hvalid
  size := hsize
  behaves := hbeh
  correct x := (h x).mono fun _ _ h => h.1
  score := by
    refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) hg
    gcongr
    obtain ⟨g', h1, h2, k, v, t, h3, d, h4, -, h5⟩ := h x
    exact le_trans (iInf₂_le t.steps ⟨g', h1, h2, k, v, t, h3, d, h4, rfl⟩) h5

/-- A larger bound, or the same one written as another fraction. -/
theorem Certified.weaken {P : Problem} {p : Program} {a b : ℕ} (h : Certified P p a b)
    (num den : ℕ) (hb : 0 < b) (hd : 0 < den) (e : a * den ≤ num * b) : Certified P p num den := by
  refine { h with score := le_trans h.score ?_ }
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hd0 : (den : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ENNReal.div_le_iff hb0 (ENNReal.natCast_ne_top b), ENNReal.div_eq_inv_mul, mul_assoc,
    ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hd0) (.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast e

end BetterBound
