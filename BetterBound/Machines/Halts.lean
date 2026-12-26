/-!
# Machines, one step at a time

A machine is given by its configurations and by `next`, which says what one step does and what
it costs. `none` means that the machine has stopped.
-/
namespace BetterBound.Machines

/-- From `c` the machine stops in `d`, and all its steps together cost `t`. -/
inductive Halts {α : Type} (next : α → Option (α × Nat)) : α → Nat → α → Prop
  | stop {c : α} : next c = none → Halts next c 0 c
  | step {c c' d : α} {k t : Nat} : next c = some (c', k) → Halts next c' t d →
      Halts next c (k + t) d

/-- A machine does only one thing: it stops in one way, at one cost. -/
theorem Halts.unique {α : Type} {next : α → Option (α × Nat)} {c d d' : α} {t t' : Nat}
    (h : Halts next c t d) (h' : Halts next c t' d') : t = t' ∧ d = d' := by
  induction h generalizing t' with
  | stop h1 =>
    cases h' with
    | stop => exact ⟨rfl, rfl⟩
    | step h2 => rw [h1] at h2; cases h2
  | step h1 _ ih =>
    cases h' with
    | stop h2 => rw [h1] at h2; cases h2
    | step h2 h3 =>
      rw [h1] at h2; cases h2
      obtain ⟨rfl, rfl⟩ := ih h3
      exact ⟨rfl, rfl⟩

end BetterBound.Machines
