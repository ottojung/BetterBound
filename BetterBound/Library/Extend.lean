import BetterBound.Rules

/-!
# Programs that start with another program

If a program starts with all procedures of another one, calls of these do the same in both, so
what is proved about them holds in both. This file uses only Lean's core library.
-/

namespace BetterBound

/-- `q` starts with the procedures of `p`. -/
def Program.StartsWith (q p : Program) : Prop := ∀ (f : Nat) g, p[f]? = some g → q[f]? = some g

theorem Program.startsWith_append (p q : Program) : Program.StartsWith (p ++ q) p :=
  fun _ _ h => keep h q

theorem eval_startsWith {p q : Program} (hq : q.StartsWith p) : ∀ n env e s r,
    eval p n env e s = some r → eval q n env e s = some r := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; simp [eval] at h
  | succ n ih =>
    intro env e s r h
    rw [eval.eq_def] at h ⊢
    simp only at h ⊢
    cases e with
    | int | bool | var => exact h
    | op o args =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, evalAll_mono (used_mono (ih env)) _ _ _ h1, h2⟩
    | call f args =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, g, h2, h3⟩ := h
      refine ⟨a, evalAll_mono (used_mono (ih env)) _ _ _ h1, g, hq _ _ h2, ?_⟩
      split at h3
      · next hl => rw [ite_eq_left hl]; exact ih _ _ _ _ h3
      · cases h3
    | ite c t e =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, h2⟩ := h
      refine ⟨a, used_mono (ih env) _ _ _ h1, ?_⟩
      split at h2
      · next hl => rw [ite_eq_left hl]; exact ih _ _ _ _ h2
      · next hl => rw [ite_eq_right hl]; exact ih _ _ _ _ h2
    | ifThen c t =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, h2⟩ := h
      refine ⟨a, used_mono (ih env) _ _ _ h1, ?_⟩
      split at h2
      · next hl => rw [ite_eq_left hl]; exact h2
      · next hl => rw [ite_eq_right hl]; exact ih _ _ _ _ h2
    | bind _ e b =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, ih _ _ _ _ h1, ih _ _ _ _ h2⟩
    | begin es =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, evalAll_mono (ih env) _ _ _ h1, h2⟩

/-- A call does the same in a program that starts with this one. -/
theorem Calls.startsWith {p q : Program} (hq : q.StartsWith p) {f args s Q}
    (h : Calls p f args s Q) : Calls q f args s Q := by
  obtain ⟨g, h1, h2, n, v, t, h3, h4⟩ := h
  exact ⟨g, hq _ _ h1, h2, n, v, t, eval_startsWith hq _ _ _ _ _ h3, h4⟩

end BetterBound
