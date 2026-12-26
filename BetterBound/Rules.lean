import BetterBound.Attr
import BetterBound.Language
/-!
# Proving what a program does
-/
namespace BetterBound

/-- An outcome that is known. -/
@[wp] theorem ex_some {α β : Type} {a : α} {b : β} {Q : α → β → Prop} :
    (∃ v t, some (a, b) = some (v, t) ∧ Q v t) ↔ Q a b := by
  constructor
  · rintro ⟨v, t, h, hq⟩; cases h; exact hq
  · exact fun h => ⟨a, b, rfl, h⟩

theorem ex_pair {α β : Type} {a : α} {b : β} {Q : α → β → Prop} :
    (∃ v t, (a = v ∧ b = t) ∧ Q v t) ↔ Q a b :=
  ⟨fun ⟨_, _, ⟨h, h'⟩, hq⟩ => h ▸ h' ▸ hq, fun h => ⟨a, b, ⟨rfl, rfl⟩, h⟩⟩

theorem exists_const_iff_nat {a : Prop} : (∃ _ : Nat, a) ↔ a := ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

theorem evalAll_mono {ev ev' : Expr → State → Option (Val × State)}
    (h : ∀ e s r, ev e s = some r → ev' e s = some r) :
    ∀ es s r, evalAll ev es s = some r → evalAll ev' es s = some r
  | [], s, r, hr => hr
  | e :: es, s, r, hr => by
    simp only [evalAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨a, h1, b, h2, h3⟩ := hr
    exact ⟨a, h _ _ _ h1, b, evalAll_mono h _ _ _ h2, h3⟩

theorem used_mono {ev ev' : Expr → State → Option (Val × State)}
    (h : ∀ e s r, ev e s = some r → ev' e s = some r) (e s r) (hr : used ev e s = some r) :
    used ev' e s = some r := by
  simp only [used, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
  obtain ⟨a, h1, h2⟩ := hr
  exact ⟨a, h _ _ _ h1, h2⟩

theorem eval_succ (p : Program) : ∀ n env e s r, eval p n env e s = some r →
    eval p (n + 1) env e s = some r := by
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
      refine ⟨a, evalAll_mono (used_mono (ih env)) _ _ _ h1, g, h2, ?_⟩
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

theorem eval_le {p : Program} {m n : Nat} (h : m ≤ n) {env e s r}
    (hr : eval p m env e s = some r) : eval p n env e s = some r := by
  induction h with
  | refl => exact hr
  | step _ ih => exact eval_succ _ _ _ _ _ _ ih

/-- `e` runs without an error, and its value and the state after it are as `Q` says. -/
def WP (p : Program) (env : List Val) (e : Expr) (s : State) (Q : Val → State → Prop) : Prop :=
  ∃ n v t, eval p n env e s = some (v, t) ∧ Q v t

/-- The same for several expressions, one after another. -/
def WPs (p : Program) (env : List Val) (es : List Expr) (s : State)
    (Q : List Val → State → Prop) : Prop :=
  ∃ n vs t, evalAll (eval p n env) es s = some (vs, t) ∧ Q vs t

/-- The same for the arguments of a call or an operation, whose values are used. -/
def WPa (p : Program) (env : List Val) (es : List Expr) (s : State)
    (Q : List Val → State → Prop) : Prop :=
  ∃ n vs t, evalAll (used (eval p n env)) es s = some (vs, t) ∧ Q vs t

/-- The procedure at position `f`, called with `args`, ends as `Q` says. -/
def Calls (p : Program) (f : Nat) (args : List Val) (s : State) (Q : Val → State → Prop) : Prop :=
  ∃ g, p[f]? = some g ∧ args.length = g.params.length ∧ WP p args g.body s Q

section
variable {p : Program} {env : List Val} {s : State} {Q Q' : Val → State → Prop}

theorem WP.mono {e} (h : WP p env e s Q) (hq : ∀ v t, Q v t → Q' v t) : WP p env e s Q' := by
  obtain ⟨n, v, t, h1, h2⟩ := h; exact ⟨n, v, t, h1, hq _ _ h2⟩

theorem Calls.mono {f args} (h : Calls p f args s Q) (hq : ∀ v t, Q v t → Q' v t) :
    Calls p f args s Q' := by
  obtain ⟨g, h1, h2, h3⟩ := h; exact ⟨g, h1, h2, h3.mono hq⟩

theorem Calls.intro {f args g} (h1 : p[f]? = some g) (h2 : args.length = g.params.length)
    (h3 : WP p args g.body s Q) : Calls p f args s Q := ⟨g, h1, h2, h3⟩

/-- The rule shared by all expressions with parts. -/
private theorem wp_shift {e : Expr} {A : Nat → Option (Val × State)}
    (h : ∀ n, eval p (n + 1) env e s = A n) :
    WP p env e s Q ↔ ∃ n v t, A n = some (v, t) ∧ Q v t := by
  constructor
  · rintro ⟨n, v, t, h1, h2⟩
    cases n with
    | zero => simp [eval] at h1
    | succ n => exact ⟨n, v, t, by rw [← h]; exact h1, h2⟩
  · rintro ⟨n, v, t, h1, h2⟩
    exact ⟨n + 1, v, t, by rw [h]; exact h1, h2⟩

@[wp] theorem wps_nil {Q} : WPs p env [] s Q ↔ Q [] s := by
  simp only [WPs, evalAll, ex_some, exists_const_iff_nat]

@[wp] theorem wps_cons {e es Q} : WPs p env (e :: es) s Q ↔
    WP p env e s fun v s => WPs p env es s fun vs s => Q (v :: vs) s := by
  constructor
  · rintro ⟨n, vs, t, h1, h2⟩
    simp only [evalAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨⟨a, s1⟩, h3, ⟨b, s2⟩, h4, h5⟩ := h1
    cases h5
    exact ⟨n, a, s1, h3, n, b, _, h4, h2⟩
  · rintro ⟨n, a, s1, h3, m, b, s2, h4, h2⟩
    refine ⟨max n m, a :: b, s2, ?_, h2⟩
    simp only [evalAll, eval_le (Nat.le_max_left n m) h3, Option.bind_eq_bind, Option.bind_some,
      evalAll_mono (fun _ _ _ => eval_le (Nat.le_max_right n m)) _ _ _ h4]

theorem used_le {m n : Nat} (h : m ≤ n) {e s r} (hr : used (eval p m env) e s = some r) :
    used (eval p n env) e s = some r := used_mono (fun _ _ _ => eval_le h) _ _ _ hr

theorem used_some {m n : Nat} (h : m ≤ n) {e s v t} (hr : eval p m env e s = some (v, t)) :
    used (eval p n env) e s = some (v, t.pay e.use) := by
  simp only [used, eval_le h hr, Option.bind_eq_bind, Option.bind_some]

@[wp] theorem wpa_nil {Q} : WPa p env [] s Q ↔ Q [] s := by
  simp only [WPa, evalAll, ex_some, exists_const_iff_nat]

@[wp] theorem wpa_cons {e es Q} : WPa p env (e :: es) s Q ↔
    WP p env e s fun v s => WPa p env es (s.pay e.use) fun vs s => Q (v :: vs) s := by
  constructor
  · rintro ⟨n, vs, t, h1, h2⟩
    simp only [evalAll, used, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨⟨a, s1⟩, ⟨⟨a', s1'⟩, h3, h3'⟩, ⟨b, s2⟩, h4, h5⟩ := h1
    cases h5; cases h3'
    exact ⟨n, _, _, h3, n, b, _, h4, h2⟩
  · rintro ⟨n, a, s1, h3, m, b, s2, h4, h2⟩
    refine ⟨max n m, a :: b, s2, ?_, h2⟩
    simp only [evalAll, used_some (Nat.le_max_left n m) h3,
      Option.bind_eq_bind, Option.bind_some,
      evalAll_mono (fun _ _ _ => used_le (Nat.le_max_right n m)) _ _ _ h4]

@[wp] theorem use_int {k} : (Expr.int k).use = 0 := rfl
@[wp] theorem use_bool {b} : (Expr.bool b).use = 0 := rfl
@[wp] theorem use_var {x} : (Expr.var x).use = 0 := rfl
@[wp] theorem use_op {o es} : (Expr.op o es).use = 1 := rfl
@[wp] theorem use_call {f es} : (Expr.call f es).use = 1 := rfl
@[wp] theorem use_ite {c t e} : (Expr.ite c t e).use = 1 := rfl
@[wp] theorem use_ifThen {c t} : (Expr.ifThen c t).use = 1 := rfl
@[wp] theorem use_bind {x e b} : (Expr.bind x e b).use = 1 := rfl
@[wp] theorem use_begin {es} : (Expr.begin es).use = 1 := rfl
@[wp] theorem pay_zero {s : State} : s.pay 0 = s := rfl

@[wp] theorem wp_int {k} : WP p env (.int k) s Q ↔ Q (.int k) s := by
  rw [wp_shift (fun n => by rw [eval])]; simp only [ex_some, exists_const_iff_nat]
@[wp] theorem wp_bool {b} : WP p env (.bool b) s Q ↔ Q (.bool b) s := by
  rw [wp_shift (fun n => by rw [eval])]; simp only [ex_some, exists_const_iff_nat]
theorem wp_var {x} : WP p env (.var x) s Q ↔ ∃ v, env[x]? = some v ∧ Q v (s.pay 1) := by
  rw [wp_shift (fun n => by rw [eval])]
  cases env[x]? <;> simp [ex_pair]

@[wp] theorem wp_var_zero {v env'} : WP p (v :: env') (.var 0) s Q ↔ Q v (s.pay 1) := by
  simp [wp_var]
@[wp] theorem wp_var_succ {v env' x} : WP p (v :: env') (.var (x + 1)) s Q ↔
    WP p env' (.var x) s Q := by simp [wp_var]

@[wp] theorem wp_op {o args} : WP p env (.op o args) s Q ↔
    WPa p env args (s.pay 1) fun vs s => ∃ v t, o.run vs s = some (v, t) ∧ Q v t := by
  rw [wp_shift (fun n => by rw [eval])]
  constructor
  · rintro ⟨n, v, t, h1, h2⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨a, h1, h3⟩ := h1
    exact ⟨n, a.1, a.2, h1, v, t, h3, h2⟩
  · rintro ⟨n, vs, s1, h1, v, t, h3, h2⟩
    exact ⟨n, v, t, by simp [h1, h3], h2⟩

@[wp] theorem wp_call {f args} : WP p env (.call f args) s Q ↔
    WPa p env args s fun vs s => Calls p f vs s Q := by
  rw [wp_shift (fun n => by rw [eval])]
  constructor
  · rintro ⟨n, v, t, h1, h2⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨a, h1, g, h3, h4⟩ := h1
    split at h4
    · next hl => exact ⟨n, a.1, a.2, h1, g, h3, hl, n, v, t, h4, h2⟩
    · cases h4
  · rintro ⟨n, vs, s1, h1, g, h3, hl, m, v, t, h4, h2⟩
    refine ⟨max n m, v, t, ?_, h2⟩
    simp only [evalAll_mono (fun _ _ _ => used_le (Nat.le_max_left n m)) _ _ _ h1,
      Option.bind_eq_bind, Option.bind_some, h3, hl, ite_true, eval_le (Nat.le_max_right n m) h4]

/-- The rule for a test. -/
private theorem used_iff {c : Expr} {B : Nat → Val → State → Option (Val × State)}
    {P : Val → State → Prop}
    (hB : ∀ m n v s r, m ≤ n → B m v s = some r → B n v s = some r)
    (hP : ∀ v s, P v s ↔ ∃ n w t, B n v s = some (w, t) ∧ Q w t) :
    (∃ n w t, (used (eval p n env) c s).bind (fun a => B n a.1 a.2) = some (w, t) ∧ Q w t) ↔
      WP p env c s fun v s => P v (s.pay c.use) := by
  constructor
  · rintro ⟨n, w, t, h1, h2⟩
    simp only [used, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨⟨a, s1⟩, ⟨⟨a', s1'⟩, h3, h3'⟩, h4⟩ := h1
    cases h3'
    exact ⟨n, _, _, h3, (hP _ _).mpr ⟨n, w, t, h4, h2⟩⟩
  · rintro ⟨n, a, s1, h3, h⟩
    obtain ⟨m, w, t, h4, h2⟩ := (hP _ _).mp h
    refine ⟨max n m, w, t, ?_, h2⟩
    rw [used_some (Nat.le_max_left n m) h3]
    exact hB _ _ _ _ _ (Nat.le_max_right n m) h4

@[wp] theorem wp_ite {c t e} : WP p env (.ite c t e) s Q ↔
    WP p env c (s.pay 1) fun v s =>
      if v = .bool false then WP p env e (s.pay c.use) Q else WP p env t (s.pay c.use) Q := by
  rw [wp_shift (fun n => by rw [eval])]
  refine used_iff (B := fun n v s => if v = .bool false then eval p n env e s else eval p n env t s)
    (P := fun v s => if v = .bool false then WP p env e s Q else WP p env t s Q) ?_ ?_
  · intro m n v s r h; split <;> exact eval_le h
  · intro v s; split <;> rfl

@[wp] theorem wp_ifThen {c t} : WP p env (.ifThen c t) s Q ↔
    WP p env c (s.pay 1) fun v s =>
      if v = .bool false then Q (.bool false) (s.pay c.use) else WP p env t (s.pay c.use) Q := by
  rw [wp_shift (fun n => by rw [eval])]
  refine used_iff (B := fun n v s => if v = .bool false then some (.bool false, s) else eval p n env t s)
    (P := fun v s => if v = .bool false then Q (.bool false) s else WP p env t s Q) ?_ ?_
  · intro m n v s r h; split
    · exact id
    · exact eval_le h
  · intro v s; split
    · simp only [ex_some, exists_const_iff_nat]
    · rfl

@[wp] theorem wp_bind {x e b} : WP p env (.bind x e b) s Q ↔
    WP p env e s fun v s => WP p (env ++ [v]) b s Q := by
  rw [wp_shift (fun n => by rw [eval])]
  constructor
  · rintro ⟨n, v, t', h1, h2⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨a, h1, h3⟩ := h1
    exact ⟨n, a.1, a.2, h1, n, v, t', h3, h2⟩
  · rintro ⟨n, a, s1, h1, m, v, t', h3, h2⟩
    refine ⟨max n m, v, t', ?_, h2⟩
    simp only [eval_le (Nat.le_max_left n m) h1, Option.bind_eq_bind, Option.bind_some,
      eval_le (Nat.le_max_right n m) h3]

@[wp] theorem wp_begin {es} : WP p env (.begin es) s Q ↔
    WPs p env es s fun vs s => ∃ v, vs.getLast? = some v ∧ Q v s := by
  rw [wp_shift (fun n => by rw [eval])]
  constructor
  · rintro ⟨n, v, t, h1, h2⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨a, h1, b, h3, h4⟩ := h1
    cases h4
    exact ⟨n, a.1, _, h1, v, h3, h2⟩
  · rintro ⟨n, vs, s1, h1, v, h3, h2⟩
    exact ⟨n, v, s1, by simp [h1, h3], h2⟩

/-! ## Operations -/

/-- `o` runs on `args` without an error and ends as `Q` says. -/
def Op.Runs (o : Op) (args : List Val) (s : State) (Q : Val → State → Prop) : Prop :=
  ∃ v t, o.run args s = some (v, t) ∧ Q v t

@[wp] theorem op_runs {o : Op} {args} :
    (∃ v t, o.run args s = some (v, t) ∧ Q v t) ↔ o.Runs args s Q := Iff.rfl
@[wp] theorem runs_add {a b : Int} : Op.add.Runs [.int a, .int b] s Q ↔
    Q (.int (a + b)) (s.pay (longest a b (a + b))) := ex_some
@[wp] theorem runs_sub {a b : Int} : Op.sub.Runs [.int a, .int b] s Q ↔
    Q (.int (a - b)) (s.pay (longest a b (a - b))) := ex_some
@[wp] theorem runs_eq {a b : Int} : Op.eq.Runs [.int a, .int b] s Q ↔
    Q (.bool (a = b)) (s.pay (shorter a b)) := ex_some
@[wp] theorem runs_lt {a b : Int} : Op.lt.Runs [.int a, .int b] s Q ↔
    Q (.bool (a < b)) (s.pay (shorter a b)) := ex_some
@[wp] theorem runs_vector {vs : List Val} : Op.vector.Runs vs s Q ↔
    Q (.vec s.heap.length) ⟨s.heap ++ [vs], s.steps + vs.length⟩ := by
  simp only [Op.Runs, Op.run, State.new, ex_some]
@[wp] theorem runs_makeVector {n : Int} {v} : Op.makeVector.Runs [.int n, v] s Q ↔
    0 ≤ n ∧ Q (.vec s.heap.length) ⟨s.heap ++ [List.replicate n.toNat v], s.steps + n.toNat⟩ := by
  simp only [Op.Runs, Op.run, State.new, List.length_replicate]
  by_cases h : 0 ≤ n
  · simp only [h, ite_true, ex_some, true_and]
  · simp [h]
@[wp] theorem runs_ref {id} {i : Int} : Op.vectorRef.Runs [.vec id, .int i] s Q ↔
    0 ≤ i ∧ ∃ cells, s.heap[id]? = some cells ∧ ∃ v, cells[i.toNat]? = some v ∧ Q v s := by
  simp only [Op.Runs, Op.run]
  by_cases h : 0 ≤ i
  · cases h1 : s.heap[id]? with
    | none => simp
    | some cells => cases h2 : cells[i.toNat]? <;> simp [h, h2, ex_pair]
  · cases h1 : s.heap[id]? <;> simp [h]
@[wp] theorem runs_set {id} {i : Int} {v} : Op.vectorSet.Runs [.vec id, .int i, v] s Q ↔
    0 ≤ i ∧ ∃ cells, s.heap[id]? = some cells ∧ i.toNat < cells.length ∧
      Q (.bool false) ⟨s.heap.set id (cells.set i.toNat v), s.steps⟩ := by
  simp only [Op.Runs, Op.run]
  cases h1 : s.heap[id]? with
  | none => simp
  | some cells =>
    by_cases h : 0 ≤ i ∧ i.toNat < cells.length
    · simp only [h, Option.bind_eq_bind, Option.bind_some, ite_true, true_and,
        exists_eq_left', Option.some.injEq]
      exact ⟨fun ⟨_, _, e, q⟩ => by cases e; exact q, fun q => ⟨_, _, rfl, q⟩⟩
    · simp only [Option.bind_eq_bind, Option.bind_some, h, ite_false]
      constructor
      · rintro ⟨_, _, h, _⟩; cases h
      · rintro ⟨h2, _, h3, h4, _⟩; cases h3; exact absurd ⟨h2, h4⟩ h
@[wp] theorem runs_length {id} : Op.vectorLength.Runs [.vec id] s Q ↔
    ∃ cells, s.heap[id]? = some cells ∧ Q (.int cells.length) s := by
  simp only [Op.Runs, Op.run]
  cases h1 : s.heap[id]? <;> simp [ex_pair]
@[wp] theorem runs_toNumber {id} : Op.toNumber.Runs [.vec id] s Q ↔
    ∃ cells, s.heap[id]? = some cells ∧ ∃ bs, bools cells = some bs ∧
      Q (.int (ofBits bs)) (s.pay bs.length) := by
  simp only [Op.Runs, Op.run]
  cases h1 : s.heap[id]? with
  | none => simp
  | some cells => cases h2 : bools cells <;> simp [h2, ex_pair]
@[wp] theorem runs_toVector {n : Int} : Op.toVector.Runs [.int n] s Q ↔
    0 ≤ n ∧ Q (.vec s.heap.length)
      ⟨s.heap ++ [(toBits n.toNat).map .bool], s.steps + (toBits n.toNat).length⟩ := by
  simp only [Op.Runs, Op.run, State.new, List.length_map]
  by_cases h : 0 ≤ n
  · simp only [h, ite_true, ex_some, true_and]
  · simp [h]
end

/-! ## Tidying up -/

@[wp] theorem pay_mk {h : List (List Val)} {n k : Nat} : State.pay ⟨h, n⟩ k = ⟨h, n + k⟩ := rfl
@[wp] theorem pay_pay {s : State} {j k : Nat} : (s.pay j).pay k = s.pay (j + k) := by
  simp [State.pay, Nat.add_assoc]
@[wp] theorem pay_heap {s : State} {k : Nat} : (s.pay k).heap = s.heap := rfl
@[wp] theorem pay_steps {s : State} {k : Nat} : (s.pay k).steps = s.steps + k := rfl

theorem bool_eq_false {c : Prop} [Decidable c] : (Val.bool (decide c) = .bool false) ↔ ¬ c := by
  simp

/-! What the length of numbers adds to the cost of `+`, `-`, `=` and `<`. -/

/-- Numbers with at most `k + 1` binary digits cost at most `k` more. -/
theorem longest_le {a b c : Int} {k : Nat} (ha : a.natAbs < 2 ^ (k + 1))
    (hb : b.natAbs < 2 ^ (k + 1)) (hc : c.natAbs < 2 ^ (k + 1)) : longest a b c ≤ k := by
  unfold longest
  by_cases h0 : max (max a.natAbs b.natAbs) c.natAbs = 0
  · rw [h0]; exact Nat.zero_le _
  · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr (by omega))

/-- Numbers up to `n` cost at most as much as `n`. -/
theorem longest_log {a b c : Int} {n : Nat} (ha : a.natAbs ≤ n) (hb : b.natAbs ≤ n)
    (hc : c.natAbs ≤ n) : longest a b c ≤ n.log2 :=
  longest_le (Nat.lt_of_le_of_lt ha Nat.lt_log2_self) (Nat.lt_of_le_of_lt hb Nat.lt_log2_self)
    (Nat.lt_of_le_of_lt hc Nat.lt_log2_self)

theorem shorter_le {a b : Int} {k : Nat} (h : a.natAbs < 2 ^ (k + 1) ∨ b.natAbs < 2 ^ (k + 1)) :
    shorter a b ≤ k := by
  unfold shorter
  by_cases h0 : min a.natAbs b.natAbs = 0
  · rw [h0]; exact Nat.zero_le _
  · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr (by omega))

theorem shorter_log {a b : Int} {n : Nat} (h : a.natAbs ≤ n ∨ b.natAbs ≤ n) :
    shorter a b ≤ n.log2 :=
  shorter_le (h.imp (Nat.lt_of_le_of_lt · Nat.lt_log2_self) (Nat.lt_of_le_of_lt · Nat.lt_log2_self))

/-- Comparing with 0 costs nothing more. -/
@[wp] theorem shorter_zero {a : Int} : shorter a 0 = 0 := by simp [shorter]
@[wp] theorem zero_shorter {a : Int} : shorter 0 a = 0 := by simp [shorter]

/-- The binary digits of a product are at most those of both numbers together. -/
theorem log2_mul_le (a b : Nat) : (a * b).log2 ≤ a.log2 + b.log2 + 1 := by
  by_cases h0 : a * b = 0
  · rw [h0]; exact Nat.zero_le _
  · refine Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr ?_)
    rw [show (a.log2 + b.log2 + 1).succ = (a.log2 + 1) + (b.log2 + 1) by omega, Nat.pow_add]
    exact Nat.mul_lt_mul'' Nat.lt_log2_self Nat.lt_log2_self

/-- A larger number has no fewer digits. -/
theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases h0 : a = 0
  · subst h0; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le h0) h)

/-- The logarithm is below a straight line, for averages. -/
theorem log2_le_line (k n : Nat) : 2 ^ k * n.log2 ≤ 2 ^ k * (k - 1) + n := by
  by_cases h0 : n = 0
  · subst h0; simp
  have h := Nat.log2_self_le h0
  by_cases hk : n.log2 < k
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
    rw [hd, Nat.pow_add] at h
    have hp : d < 2 ^ d := Nat.lt_two_pow_self
    have := Nat.mul_le_mul_left (2 ^ k) (show k + d ≤ k - 1 + 2 ^ d by omega)
    rw [Nat.mul_add _ (k - 1)] at this
    rw [hd]; omega

/-! Vectors that the program makes come after the ones that are there. -/

/-- What is in the heap stays there when vectors are added. -/
theorem keep {α : Type} {h : List α} {i : Nat} {c : α} (hi : h[i]? = some c) (h' : List α) :
    (h ++ h')[i]? = some c := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi]
@[wp] theorem get_last {α : Type} {h : List α} {c : α} : (h ++ [c])[h.length]? = some c := by simp
@[wp] theorem set_last {α : Type} {h : List α} {c d : α} :
    (h ++ [c]).set h.length d = h ++ [d] := by simp

/-! Numbers that cannot be negative stay natural numbers. -/

@[wp] theorem cast_add {a b : Nat} : (a : Int) + b = ((a + b : Nat) : Int) := rfl
@[wp] theorem cast_add_lit {a n : Nat} :
    (a : Int) + no_index (OfNat.ofNat n) = ((a + OfNat.ofNat n : Nat) : Int) := rfl
@[wp] theorem cast_sub_lit {a n : Nat} :
    ((a + no_index (OfNat.ofNat n) : Nat) : Int) - no_index (OfNat.ofNat n) = a :=
  Int.add_sub_cancel (a : Int) (n : Int)
@[wp] theorem cast_eq_lit {a n : Nat} :
    ((a : Int) = no_index (OfNat.ofNat n)) = (a = OfNat.ofNat n) := by
  simp only [eq_iff_iff]; exact Int.natCast_inj (m := a) (n := OfNat.ofNat n)

/-- Work out what is left to show about the code in front of the goal, using the
facts in the brackets. -/
syntax "step" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| step) => `(tactic| step [])
  | `(tactic| step [$xs,*]) =>
    `(tactic| simp only [wp, Int.natCast_inj, Int.natCast_eq_zero, Int.ofNat_lt, List.length_map,
      List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.length_cons, List.length_nil, List.getLast?_singleton, List.getLast?_cons_cons,
      List.set_cons_zero, List.set_cons_succ, Option.some.injEq, exists_eq_left', exists_eq_left,
      true_and, and_true, Int.toNat_natCast, Int.natCast_nonneg, ite_true, ite_false, ite_not,
      Val.bool.injEq, decide_eq_false_iff_not, Nat.zero_add, Nat.add_zero, reduceCtorEq,
      Bool.false_eq_true, Bool.true_eq_false, Nat.reduceAdd, Nat.reduceMul, Nat.add_assoc,
      Int.toNat_natCast, Int.reduceToNat, Int.reduceLE, Int.reduceLT,
      $xs,*])

/-- Go into the procedure that is called. -/
syntax "enter" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| enter) => `(tactic| enter [])
  | `(tactic| enter [$xs,*]) => `(tactic| (refine Calls.intro rfl rfl ?_; step [$xs,*]))

end BetterBound
