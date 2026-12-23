import BetterBound.Machine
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
* `Certified P p num den` is everything a submission must prove: the program
  fits the cap, halts correctly on every valid input, and its score is at most
  `num / den`.
-/

open scoped ENNReal

namespace BetterBound

/-! ## Runs -/

@[simp] theorem run_zero (p : Program) (s : State) : run p 0 s = s := rfl

theorem run_succ (p : Program) (n : Nat) (s : State) :
    run p (n + 1) s = run p n (step p s) := rfl

theorem run_add (p : Program) (m n : Nat) (s : State) :
    run p (m + n) s = run p n (run p m s) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih => rw [Nat.add_right_comm, run_succ, run_succ, ih]

theorem step_of_not_running (p : Program) (s : State) (h : s.status ≠ .running) :
    step p s = s := by
  unfold step
  cases hs : s.status <;> simp_all

theorem run_of_not_running (p : Program) (n : Nat) (s : State)
    (h : s.status ≠ .running) : run p n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, step_of_not_running p s h, ih]

/-- Once halted, more fuel changes nothing. -/
theorem run_stable (p : Program) {m n : Nat} {s : State}
    (h : (run p m s).status = .halted) (hmn : m ≤ n) : run p n s = run p m s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [run_add, run_of_not_running p k (run p m s) (by simp [h])]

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

/-- A problem version. `Input` is the type of valid inputs. -/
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

/-- Everything a submission proves about its program: it fits the size cap, it
is correct on every valid input, and its score is at most `num / den`. -/
structure Certified (P : Problem) (p : Program) (num den : Nat) : Prop where
  size : p.byteSize ≤ P.sizeCap
  correct : P.AllCorrect p
  score : P.score p ≤ (num : ℝ≥0∞) / den

end BetterBound
