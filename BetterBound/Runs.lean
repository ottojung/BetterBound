import BetterBound.Machine

/-!
# Basic facts about runs

Lemmas about `run` that need only Lean's core library, so that the language
layer and problems can use them without Mathlib.
-/

namespace BetterBound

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

end BetterBound
