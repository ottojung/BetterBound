import BetterBound.Behaves
import BetterBound.Data
import BetterBound.Distributions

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

end BetterBound
