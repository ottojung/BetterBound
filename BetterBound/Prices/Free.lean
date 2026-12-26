import BetterBound.Rules
/-!
# Steps that cost nothing

Constants, `let*`, `begin` and calls are free, so a program can do some things without paying.
`free_run` says that nothing useful can happen that way. A run that costs nothing changes no
vector, its value is a constant, and it goes the same way whatever the variables and the vectors
hold. So the constant could stand in the program in its place.
-/
namespace BetterBound

/-- A number, `#t` or `#f`. -/
def Val.plain : Val → Prop
  | .vec _ => False
  | _ => True

theorem run_steps {o : Op} {vs : List Val} {s t : State} {v : Val} (h : o.run vs s = some (v, t)) :
    s.steps ≤ t.steps := by
  unfold Op.run at h
  split at h <;>
    (try simp only [State.new, State.pay, Option.bind_eq_bind, Option.bind_eq_some_iff] at h) <;>
    grind

theorem used_eq {ev : Expr → State → Option (Val × State)} {e s v t}
    (h : used ev e s = some (v, t)) : ∃ t', ev e s = some (v, t') ∧ t = t'.pay e.use := by
  simp only [used, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, t'⟩, h1, h2⟩ := h
  cases h2; exact ⟨t', h1, rfl⟩

theorem evalAll_steps {ev : Expr → State → Option (Val × State)}
    (hev : ∀ e s v t, ev e s = some (v, t) → s.steps ≤ t.steps) :
    ∀ es s vs t, evalAll ev es s = some (vs, t) → s.steps ≤ t.steps
  | [], s, vs, t, h => by cases h; exact Nat.le_refl _
  | e :: es, s, vs, t, h => by
    simp only [evalAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, s1⟩, h1, ⟨b, s2⟩, h2, h3⟩ := h
    cases h3
    exact Nat.le_trans (hev _ _ _ _ h1) (evalAll_steps hev _ _ _ _ h2)

theorem used_steps {ev : Expr → State → Option (Val × State)}
    (hev : ∀ e s v t, ev e s = some (v, t) → s.steps ≤ t.steps) (e s v t)
    (h : used ev e s = some (v, t)) : s.steps ≤ t.steps := by
  obtain ⟨t', h1, rfl⟩ := used_eq h
  exact Nat.le_trans (hev _ _ _ _ h1) (Nat.le_add_right _ _)

/-- The steps only go up. -/
theorem eval_steps (p : Program) : ∀ n env e s v t, eval p n env e s = some (v, t) →
    s.steps ≤ t.steps := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; simp [eval] at h
  | succ n ih =>
    intro env e s v t h
    rw [eval.eq_def] at h
    cases e <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    case int | bool => cases h; exact Nat.le_refl _
    case var => obtain ⟨_, _, h⟩ := h; cases h; exact Nat.le_add_right _ _
    case op =>
      obtain ⟨⟨vs, s1⟩, h1, h2⟩ := h
      dsimp only at h2
      have := evalAll_steps (used_steps (ih env)) _ _ _ _ h1
      have := run_steps h2
      simp only [State.pay] at *; omega
    case call =>
      obtain ⟨⟨vs, s1⟩, h1, g, -, h2⟩ := h
      dsimp only at h2
      split at h2
      · exact Nat.le_trans (evalAll_steps (used_steps (ih env)) _ _ _ _ h1) (ih _ _ _ _ _ h2)
      · cases h2
    case ite =>
      obtain ⟨⟨w, s1⟩, h1, h2⟩ := h
      dsimp only at h2
      have h1 := used_steps (ih env) _ _ _ _ h1
      simp only [State.pay] at h1
      split at h2 <;> (have := ih _ _ _ _ _ h2; omega)
    case ifThen =>
      obtain ⟨⟨w, s1⟩, h1, h2⟩ := h
      dsimp only at h2
      have h1 := used_steps (ih env) _ _ _ _ h1
      simp only [State.pay] at h1
      split at h2
      · cases h2; omega
      · have := ih _ _ _ _ _ h2; omega
    case bind =>
      obtain ⟨⟨w, s1⟩, h1, h2⟩ := h
      dsimp only at h2
      exact Nat.le_trans (ih _ _ _ _ _ h1) (ih _ _ _ _ _ h2)
    case begin =>
      obtain ⟨⟨vs, s1⟩, h1, w, -, h2⟩ := h
      cases h2; exact evalAll_steps (ih env) _ _ _ _ h1

/-- Everything `ev` does for free, `ev'` does too, from every state. -/
def Free (ev ev' : Expr → State → Option (Val × State)) : Prop :=
  ∀ e s v t, ev e s = some (v, t) → t.steps = s.steps →
    v.plain ∧ t = s ∧ ∀ s', ev' e s' = some (v, s')

theorem Free.all {ev ev' : Expr → State → Option (Val × State)}
    (hs : ∀ e s v t, ev e s = some (v, t) → s.steps ≤ t.steps) (hf : Free ev ev') :
    ∀ es s vs t, evalAll ev es s = some (vs, t) → t.steps = s.steps →
      (∀ v ∈ vs, v.plain) ∧ t = s ∧ ∀ s', evalAll ev' es s' = some (vs, s')
  | [], s, vs, t, h, _ => by cases h; exact ⟨by simp, rfl, fun _ => rfl⟩
  | e :: es, s, vs, t, h, he => by
    simp only [evalAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, s1⟩, h1, ⟨b, s2⟩, h2, h3⟩ := h
    cases h3
    have l1 := hs _ _ _ _ h1
    have l2 := evalAll_steps hs _ _ _ _ h2
    obtain ⟨p1, rfl, q1⟩ := hf _ _ _ _ h1 (by simp only at *; omega)
    obtain ⟨p2, rfl, q2⟩ := Free.all hs hf _ _ _ _ h2 (by simp only at *; omega)
    refine ⟨List.forall_mem_cons.mpr ⟨p1, p2⟩, rfl, fun s' => ?_⟩
    simp only [evalAll, q1, q2, Option.bind_eq_bind, Option.bind_some]

theorem Free.used {ev ev' : Expr → State → Option (Val × State)}
    (hs : ∀ e s v t, ev e s = some (v, t) → s.steps ≤ t.steps) (hf : Free ev ev') :
    Free (used ev) (used ev') := by
  intro e s v t h he
  obtain ⟨t', h1, rfl⟩ := used_eq h
  have := hs _ _ _ _ h1
  simp only [State.pay] at he
  have h0 : e.use = 0 := by omega
  obtain ⟨p1, rfl, q1⟩ := hf _ _ _ _ h1 (by omega)
  exact ⟨p1, by rw [h0]; rfl, fun s' => by
    simp only [BetterBound.used, q1, h0, Option.bind_eq_bind, Option.bind_some]; rfl⟩

/-- **A run that costs nothing finds nothing out and changes nothing.** Its value is a constant, no
vector has changed, and with other variables `env'` and other vectors `s'` it ends the same. -/
theorem free_run (p : Program) : ∀ n env env', Free (eval p n env) (eval p n env') := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; simp [eval] at h
  | succ n ih =>
    intro env env' e s v t h he
    have st := fun env => eval_steps p n env
    rw [eval.eq_def] at h
    cases e <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    case int | bool => cases h; exact ⟨trivial, rfl, fun _ => by rw [eval]⟩
    case var => obtain ⟨_, _, h⟩ := h; cases h; simp only [State.pay] at he; omega
    case op =>
      obtain ⟨⟨vs, s1⟩, h1, h2⟩ := h
      dsimp only at h2
      have := evalAll_steps (used_steps (st env)) _ _ _ _ h1
      have := run_steps h2
      simp only [State.pay] at *; omega
    case ite =>
      obtain ⟨⟨w, s1⟩, h1, h2⟩ := h
      dsimp only at h2
      have h1 := used_steps (st env) _ _ _ _ h1
      simp only [State.pay] at h1
      split at h2 <;> (have := st _ _ _ _ _ h2; omega)
    case ifThen =>
      obtain ⟨⟨w, s1⟩, h1, h2⟩ := h
      dsimp only at h2
      have h1 := used_steps (st env) _ _ _ _ h1
      simp only [State.pay] at h1
      split at h2
      · cases h2; omega
      · have := st _ _ _ _ _ h2; omega
    case call f args =>
      obtain ⟨⟨vs, s1⟩, h1, g, hg, h2⟩ := h
      dsimp only at hg h2
      split at h2
      · next hl =>
        have l1 := evalAll_steps (used_steps (st env)) _ _ _ _ h1
        have l2 := st _ _ _ _ _ h2
        obtain ⟨-, rfl, q1⟩ := Free.all (used_steps (st env)) (Free.used (st env) (ih env env'))
          _ _ _ _ h1 (by omega)
        obtain ⟨p2, rfl, q2⟩ := ih vs vs _ _ _ _ h2 (by omega)
        exact ⟨p2, rfl, fun s' => by
          rw [eval]; simp only [q1, hg, hl, q2, Option.bind_eq_bind, Option.bind_some, ite_true]⟩
      · cases h2
    case bind x e b =>
      obtain ⟨⟨w, s1⟩, h1, h2⟩ := h
      dsimp only at h2
      have l1 := st _ _ _ _ _ h1
      have l2 := st _ _ _ _ _ h2
      obtain ⟨-, rfl, q1⟩ := ih env env' _ _ _ _ h1 (by omega)
      obtain ⟨p2, rfl, q2⟩ := ih _ (env' ++ [w]) _ _ _ _ h2 (by omega)
      exact ⟨p2, rfl, fun s' => by
        rw [eval]; simp only [q1, q2, Option.bind_eq_bind, Option.bind_some]⟩
    case begin es =>
      obtain ⟨⟨vs, s1⟩, h1, w, hw, h2⟩ := h
      cases h2
      obtain ⟨p1, rfl, q1⟩ := Free.all (st env) (ih env env') _ _ _ _ h1 he
      exact ⟨p1 _ (List.mem_of_getLast? hw), rfl, fun s' => by
        rw [eval]; simp only [q1, hw, Option.bind_eq_bind, Option.bind_some]⟩

end BetterBound
