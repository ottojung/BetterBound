import BetterBound.Machines.Numbers
import BetterBound.Prices.Free
/-!
# Counting everything that a run does

In our language constants, calls and `let*` are free, so a machine that copies a program does things
that the step count leaves out. `Ev` describes the runs of a program and counts every expression that
is evaluated. `exists_work` says that this makes no great difference: for each program that keeps to
the rules there is a number `K` such that a run of `t` steps does at most `K * (t + 1)` things.

Without steps a program could still go round in a loop, as `(define (f) (f))` does. But a round of a
loop that costs nothing is the same whatever the variables hold, so it is followed by the same round
again, and such a run never ends.
-/
namespace BetterBound.Machines

inductive Code where
  | one (e : Expr)
  | many (es : List Expr)

/-- `Ev p fit env c H vs H' w`: with the variables `env` and the heap `H`, the code `c` gives the
values `vs`, the heap is `H'` then, and `w` things were done on the way. Every number in the program and
every result of an operation that comes up is `fit`. -/
inductive Ev (p : Program) (fit : Val → Prop) :
    List Val → Code → Heap → List Val → Heap → Nat → Prop
  | int {env n H} : fit (.int n) → Ev p fit env (.one (.int n)) H [.int n] H 1
  | bool {env b H} : Ev p fit env (.one (.bool b)) H [.bool b] H 1
  | var {env x v H} : env[x]? = some v → Ev p fit env (.one (.var x)) H [v] H 1
  | op {env o es vs v H H₁ H₂ n k} : Ev p fit env (.many es) H vs H₁ n →
      o.run vs ⟨H₁, 0⟩ = some (v, ⟨H₂, k⟩) → fit v → Ev p fit env (.one (.op o es)) H [v] H₂ (n + k + 1)
  | call {env f es vs g v H H₁ H₂ n m} : Ev p fit env (.many es) H vs H₁ n → p[f]? = some g →
      vs.length = g.params.length → Ev p fit vs (.one g.body) H₁ [v] H₂ m →
      Ev p fit env (.one (.call f es)) H [v] H₂ (m + n + 1)
  | yes {env c a b v w H H₁ H₂ n m} : Ev p fit env (.one c) H [v] H₁ n → v ≠ .bool false →
      Ev p fit env (.one a) H₁ [w] H₂ m → Ev p fit env (.one (.ite c a b)) H [w] H₂ (m + n + 1)
  | no {env c a b w H H₁ H₂ n m} : Ev p fit env (.one c) H [.bool false] H₁ n →
      Ev p fit env (.one b) H₁ [w] H₂ m → Ev p fit env (.one (.ite c a b)) H [w] H₂ (m + n + 1)
  | then_ {env c a v w H H₁ H₂ n m} : Ev p fit env (.one c) H [v] H₁ n → v ≠ .bool false →
      Ev p fit env (.one a) H₁ [w] H₂ m → Ev p fit env (.one (.ifThen c a)) H [w] H₂ (m + n + 1)
  | not_ {env c a H H₁ n} : Ev p fit env (.one c) H [.bool false] H₁ n →
      Ev p fit env (.one (.ifThen c a)) H [.bool false] H₁ (n + 1)
  | bind {env x e b v w H H₁ H₂ n m} : Ev p fit env (.one e) H [v] H₁ n →
      Ev p fit (env ++ [v]) (.one b) H₁ [w] H₂ m → Ev p fit env (.one (.bind x e b)) H [w] H₂ (m + n + 1)
  | last {env e v H H₁ n} : Ev p fit env (.one e) H [v] H₁ n →
      Ev p fit env (.one (.begin [e])) H [v] H₁ (n + 1)
  | begin {env e e' es v w H H₁ H₂ n m} : Ev p fit env (.one e) H [v] H₁ n →
      Ev p fit env (.one (.begin (e' :: es))) H₁ [w] H₂ m →
      Ev p fit env (.one (.begin (e :: e' :: es))) H [w] H₂ (m + n + 1)
  | nil {env H} : Ev p fit env (.many []) H [] H 0
  | cons {env e es v vs H H₁ H₂ n m} : Ev p fit env (.one e) H [v] H₁ n →
      Ev p fit env (.many es) H₁ vs H₂ m → Ev p fit env (.many (e :: es)) H (v :: vs) H₂ (n + m)

theorem Ev.mono {p : Program} {fit fit' : Val → Prop} (hf : ∀ v, fit v → fit' v) {env c H vs H' w}
    (h : Ev p fit env c H vs H' w) : Ev p fit' env c H vs H' w := by
  induction h with
  | int h => exact .int (hf _ h)
  | bool => exact .bool
  | var h => exact .var h
  | op _ h2 h3 ih => exact .op ih h2 (hf _ h3)
  | call _ h2 h3 _ ih1 ih2 => exact .call ih1 h2 h3 ih2
  | yes _ h2 _ ih1 ih2 => exact .yes ih1 h2 ih2
  | no _ _ ih1 ih2 => exact .no ih1 ih2
  | then_ _ h2 _ ih1 ih2 => exact .then_ ih1 h2 ih2
  | not_ _ ih => exact .not_ ih
  | bind _ _ ih1 ih2 => exact .bind ih1 ih2
  | last _ ih => exact .last ih
  | begin _ _ ih1 ih2 => exact .begin ih1 ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

/-- There is only one way to run. -/
theorem Ev.unique {p : Program} {fit : Val → Prop} {env c H vs H' w} (h : Ev p fit env c H vs H' w) :
    ∀ {vs₂ H₂ w₂}, Ev p fit env c H vs₂ H₂ w₂ → vs = vs₂ ∧ H' = H₂ ∧ w = w₂ := by
  induction h with
  | int | bool | nil => intro _ _ _ h; cases h; exact ⟨rfl, rfl, rfl⟩
  | var h => intro _ _ _ h'; cases h' with | var h' => cases h.symm.trans h'; exact ⟨rfl, rfl, rfl⟩
  | op _ h2 _ ih =>
    intro _ _ _ h'
    cases h' with | op k1 k2 _ => ?_
    obtain ⟨rfl, rfl, rfl⟩ := ih k1
    cases h2.symm.trans k2; exact ⟨rfl, rfl, rfl⟩
  | call _ h2 _ _ ih1 ih2 =>
    intro _ _ _ h'
    cases h' with | call k1 k2 _ k4 => ?_
    obtain ⟨rfl, rfl, rfl⟩ := ih1 k1
    cases h2.symm.trans k2
    obtain ⟨h, rfl, rfl⟩ := ih2 k4; exact ⟨h, rfl, rfl⟩
  | yes _ h2 _ ih1 ih2 =>
    intro _ _ _ h'
    cases h' with
    | yes k1 _ k3 =>
      obtain ⟨_, rfl, rfl⟩ := ih1 k1
      obtain ⟨h, rfl, rfl⟩ := ih2 k3; exact ⟨h, rfl, rfl⟩
    | no k1 => cases (ih1 k1).1; exact absurd rfl h2
  | no _ _ ih1 ih2 =>
    intro _ _ _ h'
    cases h' with
    | yes k1 k2 => cases (ih1 k1).1; exact absurd rfl k2
    | no k1 k3 =>
      obtain ⟨_, rfl, rfl⟩ := ih1 k1
      obtain ⟨h, rfl, rfl⟩ := ih2 k3; exact ⟨h, rfl, rfl⟩
  | then_ _ h2 _ ih1 ih2 =>
    intro _ _ _ h'
    cases h' with
    | then_ k1 _ k3 =>
      obtain ⟨_, rfl, rfl⟩ := ih1 k1
      obtain ⟨h, rfl, rfl⟩ := ih2 k3; exact ⟨h, rfl, rfl⟩
    | not_ k1 => cases (ih1 k1).1; exact absurd rfl h2
  | not_ _ ih =>
    intro _ _ _ h'
    cases h' with
    | then_ k1 k2 => cases (ih k1).1; exact absurd rfl k2
    | not_ k1 => obtain ⟨_, rfl, rfl⟩ := ih k1; exact ⟨rfl, rfl, rfl⟩
  | bind _ _ ih1 ih2 =>
    intro _ _ _ h'
    cases h' with | bind k1 k2 => ?_
    obtain ⟨h, rfl, rfl⟩ := ih1 k1
    cases h
    obtain ⟨h, rfl, rfl⟩ := ih2 k2; exact ⟨h, rfl, rfl⟩
  | last _ ih =>
    intro _ _ _ h'
    cases h' with | last k1 => ?_
    obtain ⟨h, rfl, rfl⟩ := ih k1; exact ⟨h, rfl, rfl⟩
  | begin _ _ ih1 ih2 =>
    intro _ _ _ h'
    cases h' with | begin k1 k2 => ?_
    obtain ⟨_, rfl, rfl⟩ := ih1 k1
    obtain ⟨h, rfl, rfl⟩ := ih2 k2; exact ⟨h, rfl, rfl⟩
  | cons _ _ ih1 ih2 =>
    intro _ _ _ h'
    cases h' with | cons k1 k2 => ?_
    obtain ⟨h, rfl, rfl⟩ := ih1 k1
    obtain ⟨h', rfl, rfl⟩ := ih2 k2
    cases h; cases h'; exact ⟨rfl, rfl, rfl⟩

/-- What an operation costs does not depend on the steps before it. -/
theorem run_shift {o : Op} {vs : List Val} {H : Heap} {k : Nat} {v : Val} {t : State}
    (h : o.run vs ⟨H, k⟩ = some (v, t)) :
    k ≤ t.steps ∧ o.run vs ⟨H, 0⟩ = some (v, ⟨t.heap, t.steps - k⟩) := by
  unfold Op.run at h ⊢
  split at h <;>
    (try simp only [State.new, State.pay, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢) <;>
    grind

/-! ## Calls stand where they may -/

mutual
/-- Procedure number `self` calls only procedures before it, and itself as its last step. -/
def Tail (self : Nat) : Bool → Expr → Prop
  | _, .int _ | _, .bool _ | _, .var _ => True
  | _, .op _ es => Tails self es
  | l, .call f es => Tails self es ∧ (f < self ∨ l = true ∧ f = self)
  | l, .ite c t e => Tail self false c ∧ Tail self l t ∧ Tail self l e
  | l, .ifThen c t => Tail self false c ∧ Tail self l t
  | l, .bind _ e b => Tail self false e ∧ Tail self l b
  | l, .begin es => TailSeq self l es
def Tails (self : Nat) : List Expr → Prop
  | [] => True
  | e :: es => Tail self false e ∧ Tails self es
def TailSeq (self : Nat) : Bool → List Expr → Prop
  | _, [] => True
  | l, [e] => Tail self l e
  | l, e :: es => Tail self false e ∧ TailSeq self l es
end

section
variable {p : Program} {g : List Info} {self : Nat}
mutual
theorem tail_of_ok : ∀ (e : Expr) (names l), e.ok p g self names l = true → Tail self l e
  | .int _, _, _, _ | .bool _, _, _, _ | .var _, _, _, _ => by simp [Tail]
  | .op _ es, names, _, h => by
    simp only [Expr.ok, Bool.and_eq_true] at h; simp only [Tail]; exact tails_of_ok es names h.2
  | .call f es, names, l, h => by
    simp only [Expr.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [Tail]; exact ⟨tails_of_ok es names h.1.1, h.1.2⟩
  | .ite c t e, names, l, h => by
    simp only [Expr.ok, Bool.and_eq_true] at h; simp only [Tail]
    exact ⟨tail_of_ok c _ _ h.1.1.2, tail_of_ok t _ _ h.1.2, tail_of_ok e _ _ h.2⟩
  | .ifThen c t, names, l, h => by
    simp only [Expr.ok, Bool.and_eq_true] at h; simp only [Tail]
    exact ⟨tail_of_ok c _ _ h.1.2, tail_of_ok t _ _ h.2⟩
  | .bind _ e b, names, l, h => by
    simp only [Expr.ok, Bool.and_eq_true] at h; simp only [Tail]
    exact ⟨tail_of_ok e _ _ h.1.1.1.1.2, tail_of_ok b _ _ h.2⟩
  | .begin es, names, l, h => by
    simp only [Expr.ok] at h; simp only [Tail]; exact tailSeq_of_ok es _ _ h
theorem tails_of_ok : ∀ (es : List Expr) (names), argsOk p g self names es = true → Tails self es
  | [], _, _ => by simp [Tails]
  | e :: es, names, h => by
    simp only [argsOk, Bool.and_eq_true] at h; simp only [Tails]
    exact ⟨tail_of_ok e _ _ h.1.2, tails_of_ok es _ h.2⟩
theorem tailSeq_of_ok : ∀ (es : List Expr) (names l), formsOk p g self names l es = true →
    TailSeq self l es
  | [], _, _, h => by simp [formsOk] at h
  | [e], _, _, h => by simp only [formsOk] at h; simp only [TailSeq]; exact tail_of_ok e _ _ h
  | e :: e' :: es, _, _, h => by
    simp only [formsOk, Bool.and_eq_true] at h; simp only [TailSeq]
    exact ⟨tail_of_ok e _ _ h.1, tailSeq_of_ok (e' :: es) _ _ h.2⟩
end
end

/-! ## A bound for everything that is done -/

theorem work_add {a b d d₁ d₂ x y : Nat} (hx : x ≤ a * (d₁ + 1)) (hy : y ≤ b * (d₂ + 1))
    (h : d₁ + d₂ ≤ d) : x + y + 1 ≤ (a + b + 1) * (d + 1) := by
  have h1 := Nat.mul_le_mul_left a (show d₁ + 1 ≤ d + 1 by omega)
  have h2 := Nat.mul_le_mul_left b (show d₂ + 1 ≤ d + 1 by omega)
  rw [Nat.add_mul, Nat.add_mul]; omega

/-- For counting alone every number is fit. -/
def every : Val → Prop := fun _ => True

section
variable (p : Program) (body : Expr)

/-- Whatever `e` is run with, it ends up in the procedure `body` with the arguments `vs`. -/
def FreeTo (e : Expr) (vs : List Val) : Prop :=
  ∀ n env s r, eval p n env e s = some r → ∃ n₁ s₁, n₁ < n ∧ eval p n₁ vs body s₁ = some r

/-- The run of `e` from `s` to `t` either ends without a call of its own procedure, or comes to such a
call, which is its last step. So far it has done at most `K` things for each step and `K` more. -/
def Went (l : Bool) (e : Expr) (K n : Nat) (env : List Val) (s : State) (v : Val) (t : State) : Prop :=
  (∃ w, Ev p every env (.one e) s.heap [v] t.heap w ∧ w ≤ K * (t.steps - s.steps + 1)) ∨
  (l = true ∧ ∃ vs s₁ n₁ w₁, n₁ < n ∧ s.steps ≤ s₁.steps ∧ w₁ ≤ K * (s₁.steps - s.steps + 1) ∧
    eval p n₁ vs body s₁ = some (v, t) ∧
    (∀ v' H' w', Ev p every vs (.one body) s₁.heap [v'] H' w' →
      Ev p every env (.one e) s.heap [v'] H' (w' + w₁)) ∧
    (s₁.steps = s.steps → FreeTo p body e vs))

def Goes (l : Bool) (e : Expr) (K : Nat) : Prop :=
  ∀ n env s v t, eval p n env e s = some (v, t) → Went p body l e K n env s v t

/-- The same for the arguments of a call or an operation. -/
def GoesArgs (es : List Expr) (K : Nat) : Prop :=
  ∀ n env s vs t, evalAll (used (eval p n env)) es s = some (vs, t) →
    ∃ w, Ev p every env (.many es) s.heap vs t.heap w ∧ w ≤ K * (t.steps - s.steps + 1)

variable {p body}

theorem Goes.whole {e : Expr} {K : Nat} (h : Goes p body false e K) {n env s v t}
    (he : eval p n env e s = some (v, t)) :
    ∃ w, Ev p every env (.one e) s.heap [v] t.heap w ∧ w ≤ K * (t.steps - s.steps + 1) := by
  rcases h _ _ _ _ _ he with h | ⟨h, _⟩
  · exact h
  · cases h

/-- After some work the run goes on as a run of `e'`. -/
theorem Goes.after {l : Bool} {e e' : Expr} {K K' w₀ n n' : Nat} {env env' : List Val} {s s₁ t : State}
    {v : Val} (h : Goes p body l e' K') (he : eval p n' env' e' s₁ = some (v, t)) (hn : n' ≤ n)
    (hs : s.steps ≤ s₁.steps) (hw : w₀ ≤ K * (s₁.steps - s.steps + 1))
    (wrap : ∀ v' H' w', Ev p every env' (.one e') s₁.heap [v'] H' w' →
      Ev p every env (.one e) s.heap [v'] H' (w' + w₀ + 1))
    (free : s₁.steps = s.steps → ∀ vs, FreeTo p body e' vs → FreeTo p body e vs) :
    Went p body l e (K + K' + 1) n env s v t := by
  have l1 := eval_steps _ _ _ _ _ _ _ he
  rcases h _ _ _ _ _ he with ⟨w, h1, h2⟩ | ⟨h1, vs, s₂, n₁, w₁, h2, h3, h4, h5, h6, h7⟩
  · refine .inl ⟨_, wrap _ _ _ h1, ?_⟩
    have := work_add (d := t.steps - s.steps) hw h2 (by omega); omega
  · refine .inr ⟨h1, vs, s₂, n₁, w₁ + w₀ + 1, by omega, by omega, ?_, h5, fun v' H' w' h => ?_, fun h => ?_⟩
    · have := work_add (d := s₂.steps - s.steps) hw h4 (by omega); omega
    · have := wrap _ _ _ (h6 _ _ _ h)
      rwa [show w' + (w₁ + w₀ + 1) = w' + w₁ + w₀ + 1 by omega]
    · exact free (by omega) _ (h7 (by omega))

/-- What costs nothing goes the same way again. -/
theorem free_again {n m : Nat} {env env' : List Val} {e : Expr} {s t s' : State} {v : Val} {r : Val × State}
    (h : eval p n env e s = some (v, t)) (hs : t.steps = s.steps) (hr : eval p m env' e s' = some r) :
    r = (v, s') := by
  have h1 := eval_le (Nat.le_max_left n m) h
  have h2 := eval_le (Nat.le_max_right n m) hr
  rw [(free_run p _ env env' _ _ _ _ h1 hs).2.2 s'] at h2
  exact (Option.some.inj h2).symm

theorem free_again_all {n m : Nat} {env env' : List Val} {es : List Expr} {s t s' : State} {vs : List Val}
    {r : List Val × State} (h : evalAll (used (eval p n env)) es s = some (vs, t)) (hs : t.steps = s.steps)
    (hr : evalAll (used (eval p m env')) es s' = some r) : r = (vs, s') := by
  have mono : ∀ {k k' : Nat} {env}, k ≤ k' → ∀ e s r, used (eval p k env) e s = some r →
      used (eval p k' env) e s = some r := fun hk => used_mono fun _ _ _ h => eval_le hk h
  have h1 := evalAll_mono (mono (Nat.le_max_left n m)) _ _ _ h
  have h2 := evalAll_mono (mono (Nat.le_max_right n m)) _ _ _ hr
  have hst := eval_steps p (max n m)
  rw [(Free.all (used_steps (hst env)) (Free.used (hst env) (free_run p _ env env')) _ _ _ _ h1 hs).2.2 s'] at h2
  exact (Option.some.inj h2).symm

/-- A run that is back at the start without a step never ends. -/
theorem never {vs : List Val} (h : FreeTo p body body vs) : ∀ n s r, eval p n vs body s ≠ some r := by
  intro n
  induction n using Nat.strongRecOn with | _ n ih => ?_
  intro s r hr
  obtain ⟨n₁, s₁, h1, h2⟩ := h n vs s r hr
  exact ih n₁ h1 s₁ r h2

theorem goesArgs_cons {e : Expr} {es : List Expr} {K K' : Nat} (h : Goes p body false e K)
    (h' : GoesArgs p es K') : GoesArgs p (e :: es) (K + K' + 1) := fun n env s vs t he => by
  simp only [evalAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨⟨a, s₁⟩, h1, ⟨b, s₂⟩, h2, h3⟩ := he
  cases h3
  obtain ⟨s₁', h4, rfl⟩ := used_eq h1
  obtain ⟨w, h5, h6⟩ := h.whole h4
  obtain ⟨w', h7, h8⟩ := h' _ _ _ _ _ h2
  have l1 := eval_steps _ _ _ _ _ _ _ h4
  have l2 := evalAll_steps (used_steps (eval_steps p n env)) _ _ _ _ h2
  simp only [State.pay] at h7 h8 l2
  refine ⟨w + w', .cons h5 h7, ?_⟩
  have := work_add (d := s₂.steps - s.steps) h6 h8 (by omega)
  dsimp only; omega

theorem goes_ite {l : Bool} {c a b : Expr} {K K₁ K₂ : Nat} (hc : Goes p body false c K)
    (ha : Goes p body l a K₁) (hb : Goes p body l b K₂) :
    Goes p body l (.ite c a b) (K + (K₁ + K₂) + 1) := fun n env s v t he => by
  obtain _ | n := n
  · simp [eval] at he
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨⟨x, s₁⟩, h1, h2⟩ := he
  obtain ⟨s₁, h3, rfl⟩ := used_eq h1
  have l1 := eval_steps _ _ _ _ _ _ _ h3
  obtain ⟨w, h4, h5⟩ := hc.whole h3
  dsimp only [State.pay] at h2 l1 h4 h5
  have h5 : w ≤ K * (s₁.steps + c.use - s.steps + 1) := Nat.le_trans h5 (Nat.mul_le_mul_left _ (by omega))
  have more : ∀ {k}, k ≤ K₁ + K₂ → Went p body l (.ite c a b) (K + k + 1) (n + 1) env s v t →
      Went p body l (.ite c a b) (K + (K₁ + K₂) + 1) (n + 1) env s v t := by
    intro k hk h
    rcases h with ⟨w, h1, h2⟩ | ⟨h1, vs, s₂, n₁, w₁, h2, h3, h4, h5⟩
    · exact .inl ⟨w, h1, Nat.le_trans h2 (Nat.mul_le_mul_right _ (by omega))⟩
    · exact .inr ⟨h1, vs, s₂, n₁, w₁, h2, h3, Nat.le_trans h4 (Nat.mul_le_mul_right _ (by omega)), h5⟩
  split at h2
  · next hx =>
    subst hx
    exact more (by omega) (hb.after h2 (by omega) (by simp only; omega) h5 (fun _ _ _ h => .no h4 h)
      (fun h => by simp only at h; omega))
  · next hx =>
    exact more (by omega) (ha.after h2 (by omega) (by simp only; omega) h5 (fun _ _ _ h => .yes h4 hx h)
      (fun h => by simp only at h; omega))

theorem goes_then {l : Bool} {c a : Expr} {K K₁ : Nat} (hc : Goes p body false c K)
    (ha : Goes p body l a K₁) : Goes p body l (.ifThen c a) (K + K₁ + 1) := fun n env s v t he => by
  obtain _ | n := n
  · simp [eval] at he
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨⟨x, s₁⟩, h1, h2⟩ := he
  obtain ⟨s₁, h3, rfl⟩ := used_eq h1
  have l1 := eval_steps _ _ _ _ _ _ _ h3
  obtain ⟨w, h4, h5⟩ := hc.whole h3
  dsimp only [State.pay] at h2 l1 h4 h5
  have h5 : w ≤ K * (s₁.steps + c.use - s.steps + 1) := Nat.le_trans h5 (Nat.mul_le_mul_left _ (by omega))
  split at h2
  · next hx =>
    subst hx
    cases h2
    refine .inl ⟨_, .not_ h4, ?_⟩
    have := work_add (d := s₁.steps + c.use - s.steps) (d₂ := 0) (y := 0) (b := K₁) h5 (by omega) (by omega)
    dsimp only; omega
  · next hx =>
    exact ha.after h2 (by omega) (by simp only; omega) h5 (fun _ _ _ h => .then_ h4 hx h)
      (fun h => by simp only at h; omega)

theorem goes_bind {l : Bool} {x : String} {e b : Expr} {K K₁ : Nat} (hc : Goes p body false e K)
    (ha : Goes p body l b K₁) : Goes p body l (.bind x e b) (K + K₁ + 1) := fun n env s v t he => by
  obtain _ | n := n
  · simp [eval] at he
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨⟨a, s₁⟩, h1, h2⟩ := he
  obtain ⟨w, h4, h5⟩ := hc.whole h1
  refine ha.after h2 (by omega) (eval_steps _ _ _ _ _ _ _ h1) h5 (fun _ _ _ h => .bind h4 h) ?_
  intro hs vs hf m env' s' r hr
  obtain _ | m := m
  · simp [eval] at hr
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
  obtain ⟨⟨a', s₁'⟩, h6, h7⟩ := hr
  cases free_again h1 hs h6
  obtain ⟨n₁, s₂, h8, h9⟩ := hf _ _ _ _ h7
  exact ⟨n₁, s₂, by omega, h9⟩

theorem eval_begin {n : Nat} {env e e' es s r} : eval p (n + 1) env (.begin (e :: e' :: es)) s = some r ↔
    ∃ v s₁, eval p n env e s = some (v, s₁) ∧ eval p (n + 1) env (.begin (e' :: es)) s₁ = some r := by
  simp only [eval, evalAll, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨⟨v, s₁⟩, h1, _, ⟨a, h2, b, h3, h4⟩, h5⟩, w, h6, h7⟩
    cases h4; cases h5
    exact ⟨v, s₁, h1, _, ⟨a, h2, b, h3, rfl⟩, w, by simpa using h6, h7⟩
  · rintro ⟨v, s₁, h1, _, ⟨a, h2, b, h3, h4⟩, w, h6, h7⟩
    cases h4
    exact ⟨_, ⟨(v, s₁), h1, _, ⟨a, h2, b, h3, rfl⟩, rfl⟩, w, by simpa using h6, h7⟩

theorem eval_last {n : Nat} {env e s r} : eval p (n + 1) env (.begin [e]) s = some r ↔
    eval p n env e s = some r := by
  cases h : eval p n env e s <;> simp [eval, evalAll, h]

theorem goes_last {l : Bool} {e : Expr} {K : Nat} (h : Goes p body l e K) :
    Goes p body l (.begin [e]) (0 + K + 1) := fun n env s v t he => by
  obtain _ | n := n
  · simp [eval] at he
  refine h.after (w₀ := 0) (eval_last.mp he) (by omega) (Nat.le_refl _) (by omega)
    (fun _ _ _ h => .last h) ?_
  intro _ vs hf m env' s' r hr
  obtain _ | m := m
  · simp [eval] at hr
  obtain ⟨n₁, s₂, h8, h9⟩ := hf _ _ _ _ (eval_last.mp hr)
  exact ⟨n₁, s₂, by omega, h9⟩

theorem goes_begin {l : Bool} {e e' : Expr} {es : List Expr} {K K₁ : Nat} (hc : Goes p body false e K)
    (ha : Goes p body l (.begin (e' :: es)) K₁) :
    Goes p body l (.begin (e :: e' :: es)) (K + K₁ + 1) := fun n env s v t he => by
  obtain _ | n := n
  · simp [eval] at he
  obtain ⟨a, s₁, h1, h2⟩ := eval_begin.mp he
  obtain ⟨w, h4, h5⟩ := hc.whole h1
  refine ha.after h2 (by omega) (eval_steps _ _ _ _ _ _ _ h1) h5 (fun _ _ _ h => .begin h4 h) ?_
  intro hs vs hf m env' s' r hr
  obtain _ | m := m
  · simp [eval] at hr
  obtain ⟨a', s₁', h6, h7⟩ := eval_begin.mp hr
  cases free_again h1 hs h6
  exact hf _ _ _ _ h7

theorem goes_op {l : Bool} {o : Op} {es : List Expr} {K : Nat} (h : GoesArgs p es K) :
    Goes p body l (.op o es) (K + 1 + 1) := fun n env s v t he => by
  obtain _ | n := n
  · simp [eval] at he
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨⟨vs, s₁⟩, h1, h2⟩ := he
  obtain ⟨w, h3, h4⟩ := h _ _ _ _ _ h1
  have l1 := evalAll_steps (used_steps (eval_steps p n env)) _ _ _ _ h1
  obtain ⟨l2, h5⟩ := run_shift h2
  simp only [State.pay] at h3 h4 l1 l2
  refine .inl ⟨_, .op h3 h5 trivial, ?_⟩
  have := work_add (d := t.steps - s.steps) (b := 1) (d₂ := t.steps - s₁.steps) (y := t.steps - s₁.steps)
    h4 (by omega) (by omega)
  omega

/-- A procedure that does a limited number of things for each step. -/
def Slow (p : Program) (f K : Nat) : Prop := ∀ g, p[f]? = some g → ∀ n vs s v t,
  eval p n vs g.body s = some (v, t) →
    ∃ w, Ev p every vs (.one g.body) s.heap [v] t.heap w ∧ w ≤ K * (t.steps - s.steps + 1)

theorem goes_call {l : Bool} {f : Nat} {es : List Expr} {K K₁ : Nat} (h : GoesArgs p es K)
    (hf : Slow p f K₁) : Goes p body l (.call f es) (K + K₁ + 1) := fun n env s v t he => by
  obtain _ | n := n
  · simp [eval] at he
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨⟨vs, s₁⟩, h1, g, h2, h3⟩ := he
  dsimp only at h3
  split at h3
  · next hl =>
    obtain ⟨w, h4, h5⟩ := h _ _ _ _ _ h1
    obtain ⟨w', h6, h7⟩ := hf g h2 _ _ _ _ _ h3
    have l1 := evalAll_steps (used_steps (eval_steps p n env)) _ _ _ _ h1
    have l2 := eval_steps _ _ _ _ _ _ _ h3
    refine .inl ⟨_, .call h4 h2 hl h6, ?_⟩
    have := work_add (d := t.steps - s.steps) h5 h7 (by omega)
    omega
  · cases h3

theorem goes_self {f : Nat} {g : Proc} {es : List Expr} {K : Nat} (h : GoesArgs p es K)
    (hg : p[f]? = some g) : Goes p g.body true (.call f es) (K + 1) := fun n env s v t he => by
  obtain _ | n := n
  · simp [eval] at he
  simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff, hg, Option.some.injEq,
    exists_eq_left'] at he
  obtain ⟨⟨vs, s₁⟩, h1, h3⟩ := he
  split at h3
  · next hl =>
    obtain ⟨w, h4, h5⟩ := h _ _ _ _ _ h1
    have l1 := evalAll_steps (used_steps (eval_steps p n env)) _ _ _ _ h1
    refine .inr ⟨rfl, vs, s₁, n, w + 1, by omega, l1, ?_, h3, fun _ _ _ h => .call h4 hg hl h, ?_⟩
    · rw [Nat.add_mul]; omega
    · intro hs m env' s' r hr
      obtain _ | m := m
      · simp [eval] at hr
      simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff, hg, Option.some.injEq,
        exists_eq_left'] at hr
      obtain ⟨⟨vs', s₁'⟩, h6, h7⟩ := hr
      cases free_again_all h1 hs h6
      rw [ite_eq_left hl] at h7
      exact ⟨m, _, by omega, h7⟩
  · cases h3

section
variable {self : Nat} {g : Proc} (hg : p[self]? = some g) (done : ∀ f, f < self → ∃ K, Slow p f K)
include hg done
set_option linter.unusedSectionVars false

mutual
theorem exists_goes : ∀ (e : Expr) (l), Tail self l e → ∃ K, Goes p g.body l e K
  | .int _, _, _ => ⟨1, fun n env s v t he => by
      cases n <;> simp only [eval] at he <;> cases he; exact .inl ⟨1, .int trivial, by omega⟩⟩
  | .bool _, _, _ => ⟨1, fun n env s v t he => by
      cases n <;> simp only [eval] at he <;> cases he; exact .inl ⟨1, .bool, by omega⟩⟩
  | .var _, _, _ => ⟨1, fun n env s v t he => by
      cases n <;> simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      · cases he
      · obtain ⟨_, h1, h2⟩ := he; cases h2; exact .inl ⟨1, .var h1, by omega⟩⟩
  | .op _ es, _, h => by
    simp only [Tail] at h
    obtain ⟨K, h1⟩ := exists_goesArgs es h; exact ⟨_, goes_op h1⟩
  | .call f es, l, h => by
    simp only [Tail] at h
    obtain ⟨K, h1⟩ := exists_goesArgs es h.1
    rcases h.2 with h2 | ⟨rfl, rfl⟩
    · obtain ⟨K', h3⟩ := done f h2; exact ⟨_, goes_call h1 h3⟩
    · exact ⟨_, goes_self h1 hg⟩
  | .ite c a b, l, h => by
    simp only [Tail] at h
    obtain ⟨_, h1⟩ := exists_goes c _ h.1
    obtain ⟨_, h2⟩ := exists_goes a _ h.2.1
    obtain ⟨_, h3⟩ := exists_goes b _ h.2.2
    exact ⟨_, goes_ite h1 h2 h3⟩
  | .ifThen c a, l, h => by
    simp only [Tail] at h
    obtain ⟨_, h1⟩ := exists_goes c _ h.1
    obtain ⟨_, h2⟩ := exists_goes a _ h.2
    exact ⟨_, goes_then h1 h2⟩
  | .bind _ e b, l, h => by
    simp only [Tail] at h
    obtain ⟨_, h1⟩ := exists_goes e _ h.1
    obtain ⟨_, h2⟩ := exists_goes b _ h.2
    exact ⟨_, goes_bind h1 h2⟩
  | .begin es, l, h => by
    simp only [Tail] at h; exact exists_goesSeq es l h
theorem exists_goesArgs : ∀ (es : List Expr), Tails self es → ∃ K, GoesArgs p es K
  | [], _ => ⟨0, fun n env s vs t h => by cases h; exact ⟨0, .nil, Nat.zero_le _⟩⟩
  | e :: es, h => by
    simp only [Tails] at h
    obtain ⟨_, h1⟩ := exists_goes e _ h.1
    obtain ⟨_, h2⟩ := exists_goesArgs es h.2
    exact ⟨_, goesArgs_cons h1 h2⟩
theorem exists_goesSeq : ∀ (es : List Expr) (l), TailSeq self l es → ∃ K, Goes p g.body l (.begin es) K
  | [], _, _ => ⟨0, fun n env s v t he => by cases n <;> simp [eval, evalAll] at he⟩
  | [e], l, h => by
    simp only [TailSeq] at h
    obtain ⟨_, h1⟩ := exists_goes e _ h; exact ⟨_, goes_last h1⟩
  | e :: e' :: es, l, h => by
    simp only [TailSeq] at h
    obtain ⟨_, h1⟩ := exists_goes e _ h.1
    obtain ⟨_, h2⟩ := exists_goesSeq (e' :: es) _ h.2
    exact ⟨_, goes_begin h1 h2⟩
end
end

theorem slow_of_goes {f K : Nat} {g : Proc} (hg : p[f]? = some g) (h : Goes p g.body true g.body K) :
    Slow p f (2 * K) := by
  intro g' hg'
  cases hg.symm.trans hg'
  intro n
  induction n using Nat.strongRecOn with | _ n ih => ?_
  intro vs s v t he
  rcases h _ _ _ _ _ he with ⟨w, h1, h2⟩ | ⟨-, us, s₁, n₁, w₁, h2, h3, h4, h5, h6, h7⟩
  · exact ⟨w, h1, by rw [Nat.mul_assoc, Nat.two_mul]; omega⟩
  · obtain ⟨w, h8, h9⟩ := ih n₁ h2 _ _ _ _ h5
    refine ⟨_, h6 _ _ _ h8, ?_⟩
    have l1 := eval_steps _ _ _ _ _ _ _ h5
    have h10 : s₁.steps ≠ s.steps := fun h => by
      -- the round was free, so the next one is the same
      exact never (h7 h) _ _ _ h5
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s.steps + 1 ≤ s₁.steps by omega)
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le l1
    rw [show s₁.steps - s.steps + 1 = d + 2 by omega] at h4
    rw [show t.steps - s₁.steps + 1 = d' + 1 by omega] at h9
    rw [show t.steps - s.steps + 1 = d + 1 + (d' + 1) by omega]
    have : K * (d + 2) ≤ 2 * K * (d + 1) := by
      rw [Nat.mul_comm 2 K, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add]; omega

theorem exists_slow (hv : ∀ f g, p[f]? = some g → Tail f true g.body) : ∀ f, ∃ K, Slow p f K := by
  intro f
  induction f using Nat.strongRecOn with | _ f ih => ?_
  by_cases h : ∃ g, p[f]? = some g
  · obtain ⟨g, hg⟩ := h
    obtain ⟨K, h1⟩ := exists_goes hg ih _ _ (hv f g hg)
    exact ⟨_, slow_of_goes hg h1⟩
  · exact ⟨0, fun g hg => absurd ⟨g, hg⟩ h⟩

end

theorem tail_of_valid {p : Program} (h : p.valid = true) : ∀ f g, p[f]? = some g → Tail f true g.body := by
  intro f g hg
  simp only [Program.valid, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.2 f (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hg).1)
  rw [hg] at h1
  simp only [Bool.and_eq_true] at h1
  exact tail_of_ok _ _ _ h1.2

/-- **What is free makes no great difference.** For each procedure of a program that keeps to the rules
there is a number `K` so that a run of `t` steps does at most `K * (t + 1)` things. -/
theorem exists_work {p : Program} (h : p.valid = true) (f : Nat) : ∃ K, Slow p f K :=
  exists_slow (tail_of_valid h) f

end BetterBound.Machines
