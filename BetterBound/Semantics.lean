import BetterBound.Machine
import BetterBound.Runs
import BetterBound.Space
import BetterBound.Scheme
import BetterBound.Encoding
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Time, problems, scores and certificates

* `time p s` is the number of steps program `p` pays from state `s` until it
  halts, or `⊤` if it never halts (`$id-7884483084271264`).
* A `Problem` fixes its input type, how an input is put into the machine, what a
  correct final state is, a distribution `dist` over all valid inputs
  (`$id-3181722737821941`) and the size cap P.
* `score` is the expected time under `dist`, a sum in `ℝ≥0∞`.
* A problem may also require more than right answers, through `Behaves`, such
  as a limit on memory (`BetterBound.Space`). Most problems leave it at `True`.
* `Certified P p num den` is everything a submission must prove about its
  program `p`, which is written in a subset of R5RS Scheme
  (`Scheme.Program`): it keeps the rules of that subset, its machine code fits
  the cap, halts correctly on every valid input, meets `Behaves`, and its score
  is at most `num / den`.
-/

open scoped ENNReal

namespace BetterBound

/-! ## Runs -/

/-- Program `p` halts from `s`. -/
def Halts (p : Program) (s : State) : Prop := ∃ n, (run p n s).status = .halted

open Classical in
/-- The state in which `p` halts from `s`, if it halts. -/
noncomputable def final (p : Program) (s : State) : Option State :=
  if h : Halts p s then some (run p (Nat.find h) s) else none

open Classical in
/-- The number of steps `p` pays from `s` until it halts, or `⊤` if it never
halts. -/
noncomputable def time (p : Program) (s : State) : ℝ≥0∞ :=
  if h : Halts p s then ((run p (Nat.find h) s).steps : ℝ≥0∞) else ⊤

theorem final_eq {p : Program} {s : State} {n : Nat}
    (h : (run p n s).status = .halted) : final p s = some (run p n s) := by
  have hh : Halts p s := ⟨n, h⟩
  classical
  have hle : Nat.find hh ≤ n := Nat.find_min' hh h
  rw [final, dif_pos hh, run_stable p (Nat.find_spec hh) hle]

theorem time_eq {p : Program} {s : State} {n : Nat}
    (h : (run p n s).status = .halted) : time p s = (run p n s).steps := by
  have hh : Halts p s := ⟨n, h⟩
  classical
  have hle : Nat.find hh ≤ n := Nat.find_min' hh h
  rw [time, dif_pos hh, run_stable p (Nat.find_spec hh) hle]

/-! ## Problems -/

/-- A problem. `Input` is the type of valid inputs. -/
structure Problem where
  /-- The valid inputs. -/
  Input : Type
  /-- How an input is placed in the machine before the run. -/
  init : Input → State
  /-- Whether a halted final state is a correct answer for an input. -/
  Correct : Input → State → Prop
  /-- The distribution over all valid inputs. -/
  dist : PMF Input
  /-- The size cap P, in bytes of the canonical encoding. -/
  sizeCap : Nat
  /-- What else the problem requires of a program beyond right answers, such as
  a limit on memory (`BetterBound.Space`). Most problems require nothing more. -/
  Behaves : Program → Prop := fun _ => True

namespace Problem

variable (P : Problem)

/-- `p` halts with a correct answer on every valid input, including inputs of
probability zero. -/
def AllCorrect (p : Program) : Prop :=
  ∀ x, ∃ s, final p (P.init x) = some s ∧ P.Correct x s

/-- The score: the expected number of steps under the problem's distribution. -/
noncomputable def score (p : Program) : ℝ≥0∞ :=
  ∑' x, P.dist x * time p (P.init x)

end Problem

/-- Everything a submission proves about its Scheme program: it keeps the
rules that make it valid R5RS, its machine code fits the size cap, it is correct
on every valid input, it does whatever else the problem requires, and its score
is at most `num / den`. -/
structure Certified (P : Problem) (p : Scheme.Program) (num den : Nat) : Prop where
  valid : p.valid = true
  size : p.code.byteSize ≤ P.sizeCap
  correct : P.AllCorrect p.code
  behaves : P.Behaves p.code
  score : P.score p.code ≤ (num : ℝ≥0∞) / den

end BetterBound
