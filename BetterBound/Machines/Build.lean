import BetterBound.Data
import BetterBound.Scheme
/-!
# Expressions that make values

`Makes p env H e d c` says that the expression `e` makes the value `d` in at most `c` steps, the
use of the value included, and changes no vector that was there before. The lemmas put larger
expressions together from smaller ones. They serve programs that are written by a function, such
as the one that copies a given Turing machine.
-/
namespace BetterBound.Machines

theorem _root_.BetterBound.Shows.mono {h h' : Heap} (e : h <+: h') {d v} (hs : Shows h v d) :
    Shows h' v d := by
  obtain ⟨x, rfl⟩ := e; exact hs.append x

theorem _root_.BetterBound.ShowsAll.mono {h h' : Heap} (e : h <+: h') {ds vs}
    (hs : ShowsAll h vs ds) : ShowsAll h' vs ds := by
  obtain ⟨x, rfl⟩ := e; exact hs.append x

def Makes (p : Program) (env : List Val) (H : Heap) (e : Expr) (d : Data) (c : Nat) : Prop :=
  ∀ s : State, H <+: s.heap → WP p env e s fun v t =>
    s.heap <+: t.heap ∧ Shows t.heap v d ∧ t.steps + e.use ≤ s.steps + c

/-- The same for several expressions, one after another. -/
def MakesAll (p : Program) (env : List Val) (H : Heap) (es : List Expr) (ds : List Data) (c : Nat) :
    Prop :=
  ∀ s : State, H <+: s.heap → WPa p env es s fun vs t =>
    s.heap <+: t.heap ∧ ShowsAll t.heap vs ds ∧ t.steps ≤ s.steps + c

variable {p : Program} {env : List Val} {H : Heap} {e : Expr} {d : Data} {c : Nat}

theorem Makes.le {c' : Nat} (h : Makes p env H e d c) (hc : c ≤ c') : Makes p env H e d c' :=
  fun s hs => (h s hs).mono fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩

theorem makes_int {n : Int} : Makes p env H (.int n) (.int n) 0 := fun s _ => by
  rw [wp_int]; exact ⟨List.prefix_refl _, by simp [Shows], by simp [Expr.use]⟩

theorem makes_bool {b : Bool} : Makes p env H (.bool b) (.bool b) 0 := fun s _ => by
  rw [wp_bool]; exact ⟨List.prefix_refl _, by simp [Shows], by simp [Expr.use]⟩

theorem makes_var {x : Nat} {v : Val} (h1 : env[x]? = some v) (h2 : Shows H v d) :
    Makes p env H (.var x) d 1 := fun s hs => by
  rw [wp_var]
  exact ⟨v, h1, List.prefix_refl _, h2.mono hs, by simp [Expr.use, State.pay]⟩

theorem WPa.mono {es : List Expr} {s : State} {Q Q' : List Val → State → Prop}
    (h : WPa p env es s Q) (hq : ∀ v t, Q v t → Q' v t) : WPa p env es s Q' := by
  obtain ⟨n, v, t, h1, h2⟩ := h; exact ⟨n, v, t, h1, hq _ _ h2⟩

theorem makes_nil : MakesAll p env H [] [] 0 := fun s _ => by
  rw [wpa_nil]; exact ⟨List.prefix_refl _, by simp [ShowsAll], by omega⟩

theorem makes_cons {es : List Expr} {ds : List Data} {c' : Nat} (h : Makes p env H e d c)
    (h' : MakesAll p env H es ds c') : MakesAll p env H (e :: es) (d :: ds) (c + c') := fun s hs => by
  rw [wpa_cons]
  refine (h s hs).mono fun v t ⟨h1, h2, h3⟩ => ?_
  refine WPa.mono (h' (t.pay e.use) (hs.trans h1)) fun vs u ⟨h4, h5, h6⟩ => ?_
  simp only [State.pay] at h4 h6
  refine ⟨h1.trans h4, ?_, by omega⟩
  simp only [ShowsAll]
  exact ⟨v, vs, rfl, h2.mono h4, h5⟩

/-- Many expressions that each take at most `c` steps. -/
theorem makes_all {es : List Expr} {ds : List Data} (hl : es.length = ds.length)
    (h : ∀ (i : Nat) (e : Expr) (d : Data), es[i]? = some e → ds[i]? = some d → Makes p env H e d c) :
    MakesAll p env H es ds (c * es.length) := by
  induction es generalizing ds with
  | nil => cases ds with
    | nil => exact makes_nil
    | cons => simp at hl
  | cons e es ih => cases ds with
    | nil => simp at hl
    | cons d ds =>
      have := makes_cons (h 0 e d rfl rfl) (ih (by simpa using hl) fun i e d h1 h2 =>
        h (i + 1) e d (by simpa using h1) (by simpa using h2))
      rwa [List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem makes_ref {ds : List Data} {i : Nat} (h : Makes p env H e (.vec ds) c) (hi : ds[i]? = some d) :
    Makes p env H (.op .vectorRef [e, .int i]) d (c + 2) := fun s hs => by
  rw [wp_op, wpa_cons]
  refine (h (s.pay 1) hs).mono fun v t ⟨h1, h2, h3⟩ => ?_
  rw [wpa_cons, wp_int, wpa_nil]
  simp only [Shows] at h2
  obtain ⟨id, cells, rfl, h4, h5⟩ := h2
  obtain ⟨v, h6, h7⟩ := h5.get hi
  rw [op_runs, runs_ref]
  simp only [State.pay, Expr.use] at *
  exact ⟨by omega, cells, h4, v, by simpa using h6, h1, h7, by omega⟩

theorem makes_vector {es : List Expr} {ds : List Data} (h : MakesAll p env H es ds c)
    (hl : es.length = ds.length) :
    Makes p env H (.op .vector es) (.vec ds) (c + es.length + 2) := fun s hs => by
  rw [wp_op]
  refine WPa.mono (h (s.pay 1) hs) fun vs t ⟨h1, h2, h3⟩ => ?_
  rw [op_runs, runs_vector]
  simp only [State.pay, Expr.use, h2.length] at *
  refine ⟨h1.trans (List.prefix_append _ _), ?_, by omega⟩
  simp only [Shows]
  exact ⟨_, vs, rfl, by simp, h2.append _⟩

/-- Whether a value counts as true. -/
def _root_.BetterBound.Data.isTrue : Data → Bool
  | .bool b => b
  | _ => true

theorem shows_false {h : Heap} {v : Val} (hs : Shows h v d) :
    v = .bool false ↔ Data.isTrue d = false := by
  cases d with
  | int => simp only [Shows] at hs; simp [hs, Data.isTrue]
  | bool b => simp only [Shows] at hs; simp [hs, Data.isTrue]
  | vec => simp only [Shows] at hs; obtain ⟨_, _, rfl, _⟩ := hs; simp [Data.isTrue]

theorem makes_ite {t e' : Expr} {b : Data} {c' : Nat} (h : Makes p env H e b c)
    (h1 : Data.isTrue b = true → Makes p env H t d c')
    (h2 : Data.isTrue b = false → Makes p env H e' d c') :
    Makes p env H (.ite e t e') d (c + c' + 2) := fun s hs => by
  rw [wp_ite]
  refine (h (s.pay 1) hs).mono fun v u ⟨h3, h4, h5⟩ => ?_
  simp only [State.pay] at h3 h5
  split
  · next hv =>
    refine (h2 ((shows_false h4).mp hv) (u.pay e.use) (hs.trans h3)).mono fun w x ⟨h6, h7, h8⟩ =>
      ⟨h3.trans h6, h7, ?_⟩
    have : (Expr.ite e t e').use = 1 := rfl
    simp only [State.pay] at h8; omega
  · next hv =>
    refine (h1 (by simpa using mt (shows_false h4).mpr hv) (u.pay e.use) (hs.trans h3)).mono
      fun w x ⟨h6, h7, h8⟩ => ⟨h3.trans h6, h7, ?_⟩
    have : (Expr.ite e t e').use = 1 := rfl
    simp only [State.pay] at h8; omega

theorem makes_then {t e' : Expr} {b : Data} {c' : Nat} (h : Makes p env H e b c)
    (hb : b.isTrue = true) (h1 : Makes p env H t d c') : Makes p env H (.ite e t e') d (c + c' + 2) :=
  makes_ite h (fun _ => h1) fun h => by rw [hb] at h; cases h

theorem makes_else {t e' : Expr} {b : Data} {c' : Nat} (h : Makes p env H e b c)
    (hb : b.isTrue = false) (h1 : Makes p env H e' d c') : Makes p env H (.ite e t e') d (c + c' + 2) :=
  makes_ite h (fun h => by rw [hb] at h; cases h) fun _ => h1

/-! ## Procedures -/

/-- The procedure `f`, called with the values `ds`, gives the value `d` in at most `c` steps, and
changes no vector that was there before. -/
def Does (p : Program) (f : Nat) (ds : List Data) (d : Data) (c : Nat) : Prop :=
  ∀ (H : Heap) (vs : List Val) (t : Nat), ShowsAll H vs ds → Calls p f vs ⟨H, t⟩ fun v s =>
    H <+: s.heap ∧ Shows s.heap v d ∧ s.steps ≤ t + c

theorem Does.le {f : Nat} {ds : List Data} {c' : Nat} (h : Does p f ds d c) (hc : c ≤ c') :
    Does p f ds d c' :=
  fun H vs t hs => (h H vs t hs).mono fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩

/-- It is enough to look at the body. -/
theorem does_of {f : Nat} {ds : List Data} (g : Proc) (hf : p[f]? = some g)
    (hl : ds.length = g.params.length) (h : ∀ H vs, ShowsAll H vs ds → Makes p vs H g.body d c) :
    Does p f ds d c := fun H vs t hs =>
  Calls.intro hf (hs.length.trans hl) <| (h H vs hs ⟨H, t⟩ (List.prefix_refl _)).mono
    fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by simp only at h3; omega⟩

theorem makes_arg {ds : List Data} {x : Nat} (hs : ShowsAll H env ds) (hx : ds[x]? = some d) :
    Makes p env H (.var x) d 1 := by
  obtain ⟨v, h1, h2⟩ := hs.get hx
  exact makes_var h1 h2

theorem makes_call {f : Nat} {es : List Expr} {ds : List Data} {c' : Nat}
    (h : MakesAll p env H es ds c) (hf : Does p f ds d c') :
    Makes p env H (.call f es) d (c + c' + 1) := fun s hs => by
  rw [wp_call]
  refine WPa.mono (h s hs) fun vs t ⟨h1, h2, h3⟩ => ?_
  refine (hf t.heap vs t.steps h2).mono fun v u ⟨h4, h5, h6⟩ => ⟨h1.trans h4, h5, ?_⟩
  have : (Expr.call f es).use = 1 := rfl
  omega

theorem showsAll_cons {vs : List Val} {ds : List Data} :
    ShowsAll H vs (d :: ds) ↔ ∃ v ws, vs = v :: ws ∧ Shows H v d ∧ ShowsAll H ws ds := by
  simp [ShowsAll]

/-- A test, and then one of two ways to go on. -/
theorem wp_test {t e' : Expr} {b : Data} {s : State} {Q : Val → State → Prop} (h : Makes p env H e b c)
    (hs : H <+: s.heap)
    (h1 : b.isTrue = true → ∀ u : State, s.heap <+: u.heap → u.steps ≤ s.steps + c + 1 → WP p env t u Q)
    (h2 : b.isTrue = false → ∀ u : State, s.heap <+: u.heap → u.steps ≤ s.steps + c + 1 →
      WP p env e' u Q) : WP p env (.ite e t e') s Q := by
  rw [wp_ite]
  refine (h (s.pay 1) hs).mono fun v u ⟨h3, h4, h5⟩ => ?_
  simp only [State.pay] at h3 h5
  split
  · next hv => exact h2 ((shows_false h4).mp hv) _ h3 (by simp only [State.pay]; omega)
  · next hv => exact h1 (by simpa using mt (shows_false h4).mpr hv) _ h3 (by simp only [State.pay]; omega)

/-- A call as the last step. -/
theorem wp_last {f : Nat} {es : List Expr} {ds : List Data} {s : State} {Q : Val → State → Prop}
    (h : MakesAll p env H es ds c) (hs : H <+: s.heap)
    (h1 : ∀ vs H' t', ShowsAll H' vs ds → t' ≤ s.steps + c → Calls p f vs ⟨H', t'⟩ Q) :
    WP p env (.call f es) s Q := by
  rw [wp_call]
  exact WPa.mono (h s hs) fun vs t ⟨_, h3, h4⟩ => h1 vs t.heap t.steps h3 h4

/-- Find the value of an expression and what it costs, going through it from the outside in. -/
syntax "makes" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| makes) => `(tactic| makes [])
  | `(tactic| makes [$ts,*]) => do
    let calls ← ts.getElems.mapM fun t => `(tactic| exact $t)
    `(tactic| first
      | exact makes_int | exact makes_bool | exact makes_nil
      | exact makes_arg (by assumption) rfl
      | (apply makes_cons; (focus makes [$ts,*]); (focus makes [$ts,*]))
      | (apply makes_ref; (focus makes [$ts,*]); (focus rfl))
      | (apply makes_vector; (focus makes [$ts,*]); (focus rfl))
      | (apply makes_then; (focus makes [$ts,*]); (focus rfl); (focus makes [$ts,*]))
      | (apply makes_else; (focus makes [$ts,*]); (focus rfl); (focus makes [$ts,*]))
      | (apply makes_call; (focus makes [$ts,*]); (focus first $[| $calls:tactic]* | assumption)))

/-- The same for a procedure: its steps are what its body costs. What is left to show is that the
bound is large enough. -/
syntax "does" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| does) => `(tactic| does [])
  | `(tactic| does [$ts,*]) => `(tactic|
      (refine does_of _ rfl rfl ?_; intro _ _ _; apply Makes.le
       focus (dsimp only; makes [$ts,*])))

/-! ## Choosing between many cases -/

/-- `(if (= e n) (f n) ... (if (= e 1) (f 1) (f 0)))`, where `e` is a number up to `n`. -/
def switch (e : Expr) : Nat → (Nat → Expr) → Expr
  | 0, f => f 0
  | n + 1, f => .ite (.op .eq [e, .int (n + 1 : Nat)]) (f (n + 1)) (switch e n f)

theorem wp_switch {f : Nat → Expr} {j : Nat} {Q : Val → State → Prop} :
    ∀ (n : Nat) (s : State), Makes p env H e (.int j) c → j ≤ n → H <+: s.heap →
    (∀ t : State, s.heap <+: t.heap → t.steps ≤ s.steps + n * (c + n + 3) → WP p env (f j) t Q) →
    WP p env (switch e n f) s Q
  | 0, s, _, hj, hs, h => by
    obtain rfl : j = 0 := by omega
    exact h s (List.prefix_refl _) (by omega)
  | n + 1, s, he, hj, hs, h => by
    rw [switch, wp_ite, wp_op, wpa_cons]
    refine (he ((s.pay 1).pay 1) hs).mono fun v t ⟨h1, h2, h3⟩ => ?_
    simp only [Shows] at h2; subst h2
    rw [wpa_cons, wp_int, wpa_nil, op_runs, runs_eq]
    simp only [State.pay, Expr.use, Nat.add_zero] at *
    have h4 : shorter j (n + 1 : Nat) ≤ n := by
      refine Nat.le_trans (shorter_log (n := n + 1) (.inr (by simp; omega))) ?_
      exact Nat.le_of_lt_succ (Nat.log2_lt (by omega) |>.mpr Nat.lt_two_pow_self)
    have h5 : (n + 1) * (c + (n + 1) + 3) = n * (c + n + 3) + n + (c + n + 4) := by
      simp only [Nat.succ_mul, Nat.mul_add]; omega
    split
    · next h6 =>
      have h6 : j ≠ n + 1 := by rintro rfl; simp at h6
      refine wp_switch n _ he (by omega) (hs.trans h1) fun u h7 h8 => ?_
      exact h u (h1.trans h7) (by simp only at h8; omega)
    · next h6 =>
      have h6 : j = n + 1 := by
        have := Classical.byContradiction fun h7 : ¬ (j : Int) = (n + 1 : Nat) =>
          h6 (by simp only [h7, decide_false])
        omega
      subst h6
      exact h _ h1 (by simp only; omega)

/-! ## Keeping to the rules -/

/-- An expression that may be an argument: it gives a value, writes to nothing, and keeps to the
rules. -/
def Fine (p : Program) (g : List Info) (self : Nat) (names : List String) (e : Expr) : Prop :=
  e.value g = true ∧ e.writes g = false ∧ e.ok p g self names false = true

section
variable {p : Program} {g : List Info} {self : Nat} {names : List String} {last : Bool}

theorem fine_int {n : Int} : Fine p g self names (.int n) := by
  simp [Fine, Expr.value, Expr.writes, Expr.ok]
theorem fine_bool {b : Bool} : Fine p g self names (.bool b) := by
  simp [Fine, Expr.value, Expr.writes, Expr.ok]
theorem fine_var {x : Nat} (h : x < names.length) : Fine p g self names (.var x) := by
  simp [Fine, Expr.value, Expr.writes, Expr.ok, h]

theorem argsOk_of {es : List Expr} (h : ∀ e ∈ es, Fine p g self names e) :
    argsOk p g self names es = true ∧ anyWrites g es = false := by
  induction es with
  | nil => simp [argsOk, anyWrites]
  | cons e es ih =>
    obtain ⟨h1, h2, h3⟩ := h e (by simp)
    obtain ⟨h4, h5⟩ := ih fun e he => h e (by simp [he])
    simp [argsOk, anyWrites, *]

theorem fine_op {o : Op} {es : List Expr} (h : ∀ e ∈ es, Fine p g self names e)
    (ho : o.takes es.length = true) (h' : o ≠ .vectorSet) : Fine p g self names (.op o es) := by
  obtain ⟨h1, h2⟩ := argsOk_of h
  refine ⟨?_, ?_, by simp [Expr.ok, ho, h1]⟩
  · cases o <;> first | rfl | exact absurd rfl h'
  · cases o <;> first | exact absurd rfl h' | simpa [Expr.writes] using h2

theorem call_ok {f : Nat} {es : List Expr} {q : Proc} (h : ∀ e ∈ es, Fine p g self names e)
    (hf : p[f]? = some q) (hq : q.params.length = es.length) (hs : f < self ∨ last = true ∧ f = self) :
    (Expr.call f es).ok p g self names last = true := by
  obtain ⟨h1, -⟩ := argsOk_of h
  simpa [Expr.ok, h1, hf, hq] using hs

theorem fine_call {f : Nat} {es : List Expr} {q : Proc} (h : ∀ e ∈ es, Fine p [] self names e)
    (hf : p[f]? = some q) (hq : q.params.length = es.length) (hs : f < self) :
    Fine p [] self names (.call f es) := by
  obtain ⟨-, h2⟩ := argsOk_of h
  exact ⟨by simp [Expr.value], by simp [Expr.writes, h2], call_ok h hf hq (.inl hs)⟩

/-- An expression that may be the last step: it gives a value, writes to nothing, and keeps to the
rules. -/
def Last (p : Program) (self : Nat) (names : List String) (e : Expr) : Prop :=
  e.value [] = true ∧ e.writes [] = false ∧ e.ok p [] self names true = true

theorem last_call {f : Nat} {es : List Expr} {q : Proc} (h : ∀ e ∈ es, Fine p [] self names e)
    (hf : p[f]? = some q) (hq : q.params.length = es.length) (hs : f ≤ self) :
    Last p self names (.call f es) := by
  obtain ⟨-, h2⟩ := argsOk_of h
  exact ⟨by simp [Expr.value], by simp [Expr.writes, h2], call_ok h hf hq
    ((Nat.lt_or_eq_of_le hs).imp id fun h => ⟨rfl, h⟩)⟩

theorem last_var {x : Nat} (h : x < names.length) : Last p self names (.var x) := by
  simp [Last, Expr.value, Expr.writes, Expr.ok, h]

theorem last_ite {c t e : Expr} (hc : Fine p [] self names c) (ht : Last p self names t)
    (he : Last p self names e) : Last p self names (.ite c t e) := by
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨h4, h5, h6⟩ := ht
  obtain ⟨h7, h8, h9⟩ := he
  simp [Last, Expr.value, Expr.writes, Expr.ok, *]

theorem fine_ite {c t e : Expr} (hc : Fine p g self names c) (ht : Fine p g self names t)
    (he : Fine p g self names e) : Fine p g self names (.ite c t e) := by
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨h4, h5, h6⟩ := ht
  obtain ⟨h7, h8, h9⟩ := he
  simp [Fine, Expr.value, Expr.writes, Expr.ok, *]

theorem switch_value {e : Expr} {n : Nat} {f : Nat → Expr} (h : ∀ j, (f j).value g = true) :
    (switch e n f).value g = true := by
  induction n with
  | zero => exact h 0
  | succ n ih => simp [switch, Expr.value, h, ih]

theorem switch_ok {e : Expr} {n : Nat} {f : Nat → Expr} (he : Fine p g self names e)
    (h : ∀ j, (f j).ok p g self names last = true) :
    (switch e n f).ok p g self names last = true := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    obtain ⟨-, -, h1⟩ := fine_op (p := p) (g := g) (self := self) (names := names) (o := .eq)
      (es := [e, .int (n + 1 : Nat)])
      (by simp [he, fine_int]) rfl (by simp)
    simp only [switch, Expr.ok, Expr.value, h, ih, Bool.true_and, Bool.and_true]
    simpa [Expr.ok] using h1

theorem last_switch {e : Expr} {n : Nat} {f : Nat → Expr} (he : Fine p [] self names e)
    (h : ∀ j, Last p self names (f j)) : Last p self names (switch e n f) := by
  refine ⟨switch_value fun j => (h j).1, ?_, switch_ok he fun j => (h j).2.2⟩
  induction n with
  | zero => exact (h 0).2.1
  | succ n ih => simp [switch, Expr.writes, anyWrites, he.2.1, (h _).2.1, ih]

theorem forall_mem_three {α : Type} {P : α → Prop} {a b c : α} (ha : P a) (hb : P b) (hc : P c) :
    ∀ e ∈ [a, b, c], P e := by simp [ha, hb, hc]
theorem forall_mem_four {α : Type} {P : α → Prop} {a b c d : α} (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) : ∀ e ∈ [a, b, c, d], P e := by simp [ha, hb, hc, hd]
theorem forall_mem_two {α : Type} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ e ∈ [a, b], P e := by simp [ha, hb]
end

end BetterBound.Machines
