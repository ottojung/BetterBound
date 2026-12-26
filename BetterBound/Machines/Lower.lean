import BetterBound.Machines.Ops
/-!
# Programs as commands

An expression becomes a command that puts its value into a register `r` and uses the registers from
`r` on for everything else. A call of an earlier procedure is replaced by the commands of that
procedure. A procedure that calls itself becomes a loop: the call puts the new arguments in the place
of the old ones and sets a flag, and the loop goes on as long as the flag is set.
-/
namespace BetterBound.Machines

/-- Copy `n` registers from `r` on to those from `base` on. -/
def moves (base r : Nat) : Nat → Cmd
  | 0 => .skip
  | n + 1 => .seq (moves base r n) (move (base + n) (r + n))

section
variable (done : Nat → Nat → Cmd) (self base n : Nat)

mutual
/-- The command for an expression in the procedure number `self`, whose `n` arguments are in the
registers from `base` on, followed by the flag. The variables are in the registers `ρ`. -/
def low : Expr → List Nat → Nat → Cmd
  | .int z, _, r => if 0 ≤ z then .seq (.const r z.natAbs) (.add r r 4) else .seq (.const r z.natAbs) (.sub r 4 r)
  | .bool b, _, r => .const r b.toNat
  | .var x, ρ, r => move r (ρ.getD x 0)
  | .op o es, ρ, r => .seq (lows es ρ r) (opCmd r o es.length)
  | .call f es, ρ, r => .seq (lows es ρ r)
      (if f = self then .seq (moves base r n) (.const (base + n) 1) else done f r)
  | .ite c a b, ρ, r => .seq (low c ρ r) (.ifLess 0 r (low a ρ r) (low b ρ r))
  | .ifThen c a, ρ, r => .seq (low c ρ r) (.ifLess 0 r (low a ρ r) .skip)
  | .bind _ e b, ρ, r => .seq (low e ρ r) (.seq (low b (ρ ++ [r]) (r + 1)) (move r (r + 1)))
  | .begin es, ρ, r => lowSeq es ρ r
/-- Arguments go to one register after the other. -/
def lows : List Expr → List Nat → Nat → Cmd
  | [], _, _ => .skip
  | e :: es, ρ, r => .seq (low e ρ r) (lows es ρ (r + 1))
def lowSeq : List Expr → List Nat → Nat → Cmd
  | [], _, _ => .skip
  | [e], ρ, r => low e ρ r
  | e :: es, ρ, r => .seq (low e ρ r) (lowSeq es ρ r)
end
end

/-- The command for procedure number `f`. The arguments are in the registers from `base` on, and the
value comes to `base`. -/
def lowProc (done : Nat → Nat → Cmd) (f : Nat) (g : Proc) (base : Nat) : Cmd :=
  let n := g.params.length
  .seq (.const (base + n) 1) (.seq
    (.while 0 (base + n) (.seq (.const (base + n) 0)
      (low done f base n g.body (List.range' base n) (base + n + 1))))
    (move base (base + n + 1)))

/-- The commands for the first `k` procedures of a program. -/
def lowAll (p : Program) : Nat → Nat → Nat → Cmd
  | 0 => fun _ _ => .skip
  | k + 1 => fun f base =>
    if f = k then (match p[k]? with | some g => lowProc (lowAll p k) k g base | none => .skip)
    else lowAll p k f base

/-! ## The commands do what the program does -/

section
variable {p : Program} {lo B K : Nat}

theorem Ready.next {r r' : Nat} {s s' : Store} (h : Ready K r s) (hs : Same r s s') (hr : 5 ≤ r') : Ready K r' s' :=
  have := h.high
  ⟨by rw [hs 0 (by omega) (by omega)]; exact h.zero, by rw [hs 1 (by omega) (by omega)]; exact h.one,
    by rw [hs 4 (by omega) (by omega)]; exact h.shift, hr⟩

theorem Same.trans {r r' : Nat} {s s' s'' : Store} (h : Same r s s') (h' : Same r' s' s'') (hr : r ≤ r') :
    Same r s s'' := fun i h1 h2 => (h' i (by omega) h2).trans (h i h1 h2)

theorem Same.le {r r' : Nat} {s s' : Store} (h : Same r' s s') (hr : r ≤ r') : Same r s s' :=
  fun i h1 h2 => h i (by omega) h2

/-- The procedure `f`, called with its arguments from `r` on, gives its value in `r`. -/
def Calling (p : Program) (lo B K : Nat) (c : Nat → Cmd) (f : Nat) : Prop :=
  ∀ g, p[f]? = some g → ∀ r A H s vs v H' w, Ready K r s → Small B s → Rep lo K A H s.mem (s.reg 3) →
    vs.length = g.params.length → (∀ i v, vs[i]? = some v → Enc K A v (s.reg (r + i))) →
    s.reg 3 + w + 4 * K ≤ B → Ev p (Fits K) vs (.one g.body) H [v] H' w →
    Run lo B (c r) s (20 * w + 5) (Ends lo K r A s v H' w)

/-- What holds before the command for an expression. -/
structure Start (lo B K base n r : Nat) (A : List Nat) (H : Heap) (s : Store) (ρ : List Nat)
    (env : List Val) (w : Nat) : Prop where
  ready : Ready K r s
  small : Small B s
  above : base + n < r
  rep : Rep lo K A H s.mem (s.reg 3)
  length : ρ.length = env.length
  held : ∀ x v, env[x]? = some v → 5 ≤ ρ.getD x 0 ∧ ρ.getD x 0 < r ∧ Enc K A v (s.reg (ρ.getD x 0))
  room : s.reg 3 + w + 4 * K ≤ B

/-- What holds after `t` instructions of the command: it has the value, or it has come to a call of the
procedure itself. -/
def Out (p : Program) (lo K base n : Nat) (body : Expr) (l : Bool) (r : Nat) (A : List Nat) (s : Store)
    (v : Val) (H' : Heap) (w t : Nat) (s' : Store) : Prop :=
  (t + 5 ≤ 20 * w ∧ Ends lo K r A s v H' w s') ∨
  (l = true ∧ ∃ vs H₁ w₁ A', t + 5 + 20 * w₁ ≤ 20 * w ∧ A <+: A' ∧ Rep lo K A' H₁ s'.mem (s'.reg 3) ∧
    s'.reg 3 + w₁ ≤ s.reg 3 + w ∧ vs.length = n ∧
    (∀ i v, vs[i]? = some v → Enc K A' v (s'.reg (base + i))) ∧ s'.reg (base + n) = 1 ∧ Same base s s' ∧
    Ev p (Fits K) vs (.one body) H₁ [v] H' w₁)

section
variable {base n r : Nat} {A : List Nat} {H H' H₁ : Heap} {s s₁ : Store} {ρ : List Nat} {env : List Val}
  {body : Expr} {l : Bool} {v u : Val} {w w₀ w₁ t t₀ t₁ : Nat}

theorem Start.high (h : Start lo B K base n r A H s ρ env w) : 5 ≤ r := h.ready.high

theorem Start.le (h : Start lo B K base n r A H s ρ env w) (hw : w₁ ≤ w) :
    Start lo B K base n r A H s ρ env w₁ :=
  { h with room := by have := h.room; omega }

/-- After a part of the work the next part can start. -/
theorem Start.next (h : Start lo B K base n r A H s ρ env w) (he : Ends lo K r A s u H₁ w₀ s₁)
    (hs : Small B s₁) (hw : w₁ + w₀ ≤ w) :
    ∃ A₁, A <+: A₁ ∧ Enc K A₁ u (s₁.reg r) ∧ s₁.reg 3 ≤ s.reg 3 + w₀ ∧ Same r s s₁ ∧
      Start lo B K base n r A₁ H₁ s₁ ρ env w₁ := by
  obtain ⟨A₁, h1, h2, h3, h4, h5⟩ := he
  refine ⟨A₁, h1, h3, h4, h5, h.ready.next h5 h.high, hs, h.above, h2, h.length, fun x v hx => ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h.held x v hx
    exact ⟨a1, a2, by rw [h5 _ a2 (by omega)]; exact a3.grow h1⟩
  · have := h.room; omega

theorem Out.after {A₁ : List Nat} {s' : Store} (ha : A <+: A₁) (htop : s₁.reg 3 ≤ s.reg 3 + w₀)
    (hs : Same r s s₁) (hb : base ≤ r) (h : Out p lo K base n body l r A₁ s₁ v H' w₁ t₁ s')
    (hw : w₁ + w₀ ≤ w) (ht : t + 20 * w₁ ≤ t₁ + 20 * w) : Out p lo K base n body l r A s v H' w t s' := by
  rcases h with ⟨h1, A', h2, h3, h4, h5, h6⟩ | ⟨h0, vs, H₂, w₂, A', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact .inl ⟨by omega, A', ha.trans h2, h3, h4, by omega, hs.trans h6 (Nat.le_refl _)⟩
  · exact .inr ⟨h0, vs, H₂, w₂, A', by omega, ha.trans h2, h3, by omega, h5, h6, h7,
      (hs.le hb).trans h8 (Nat.le_refl _), h9⟩

theorem Out.whole {s' : Store} (h : Out p lo K base n body false r A s v H' w t s') :
    t + 5 ≤ 20 * w ∧ Ends lo K r A s v H' w s' := by
  rcases h with h | ⟨h, _⟩
  · exact h
  · cases h

theorem out_of_run {c : Cmd} (hs : Small B s) (h : Run lo B c s t (Ends lo K r A s v H' w)) (ht : t + 5 ≤ 20 * w) :
    ∃ t s', Ex lo B c s t s' ∧ Small B s' ∧ Out p lo K base n body l r A s v H' w t s' := by
  obtain ⟨t', s', h1, h2, h3⟩ := h
  exact ⟨t', s', h1, h1.small hs, .inl ⟨by omega, h3⟩⟩

theorem moves_ok (hr : r > base) (hb : 5 ≤ base) : ∀ (n : Nat), base + n ≤ r → ∀ s, Small B s →
    Run lo B (moves base r n) s n fun s' => s'.mem = s.mem ∧ (∀ i, i < n → s'.reg (base + i) = s.reg (r + i)) ∧
      (∀ i, i < base ∨ base + n ≤ i → s'.reg i = s.reg i)
  | 0, _, s, _ => .skip ⟨rfl, by omega, fun _ _ => rfl⟩
  | n + 1, h, s, hs => by
    obtain ⟨t, s', h1, h2, h3, h4, h5⟩ := moves_ok hr hb n (by omega) s hs
    have hs' := h1.small hs
    have hz := hs'.zero
    have := hs'.reg (r + n)
    refine ⟨_, _, .seq h1 (.add (by omega) (by omega)), by omega, h3, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h : i = n
      · subst h; regs [hz]; exact h5 _ (.inr (by omega))
      · regs [ne_eq]; exact h4 i (by omega)
    · regs [ne_eq]; exact h5 i (by omega)

end

theorem enc_test {A : List Nat} {H : Heap} {mem : Nat → Nat} {top x : Nat} {v : Val} (hlo : 0 < lo)
    (h : Rep lo K A H mem top) (he : Enc K A v x) : 0 < x ↔ v ≠ .bool false := by
  cases v with
  | int z => simp only [Enc] at he; simp; omega
  | bool b => simp only [Enc] at he; subst he; cases b <;> simp
  | vec id =>
    simp only [Enc] at he
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp he
    have h3 : id < H.length := h.size ▸ h1
    have := (h.block he (List.getElem?_eq_getElem h3)).1
    simp; omega

section
variable {done : Nat → Nat → Cmd} {self base n : Nat} {g : Proc} (hlo : 0 < lo) (hbase : 5 ≤ base)
  (hg : p[self]? = some g) (hn : n = g.params.length)
  (hdone : ∀ f, f < self → Calling p lo B K (done f) f)
include hlo hbase hg hn hdone
set_option linter.unusedSectionVars false

mutual
theorem low_ok : ∀ (e : Expr) {l r A H s ρ env v H' w}, Tail self l e → Start lo B K base n r A H s ρ env w →
    Ev p (Fits K) env (.one e) H [v] H' w →
    ∃ t s', Ex lo B (low done self base n e ρ r) s t s' ∧ Small B s' ∧ Out p lo K base n g.body l r A s v H' w t s'
  | .int z, l, r, A, H, s, ρ, env, v, H', w, _, hs, he => by
    cases he with | int hf => ?_
    have h5 := hs.high; have h4 := hs.ready.shift; have hB := hs.room
    simp only [Fits] at hf
    simp only [low]
    split
    · refine out_of_run hs.small (t := 1 + 1) (.seq (.const (by omega) (by omega) (.add (by omega) ?_
        (ends_reg hs.rep rfl ?_ ?_ ?_)))) (by omega)
      · regs [h4]; omega
      · regs [ne_eq]
      · regs [h4, Enc]; omega
      · intro i h1 h2; regs [ne_eq]
    · refine out_of_run hs.small (t := 1 + 1) (.seq (.const (by omega) (by omega) (.sub (by omega) ?_
        (ends_reg hs.rep rfl ?_ ?_ ?_)))) (by omega)
      · regs [h4]; omega
      · regs [ne_eq]
      · regs [h4, Enc]; omega
      · intro i h1 h2; regs [ne_eq]
  | .bool b, l, r, A, H, s, ρ, env, v, H', w, _, hs, he => by
    cases he
    have hB := hs.small.reg 1
    rw [hs.small.one] at hB
    exact out_of_run hs.small (const_ok hs.ready hs.rep hB) (by omega)
  | .var x, l, r, A, H, s, ρ, env, v, H', w, _, hs, he => by
    cases he with | var hx => ?_
    obtain ⟨h1, h2, h3⟩ := hs.held x v hx
    have hz := hs.ready.zero
    have := hs.small.reg (ρ.getD x 0)
    simp only [low, move]
    refine out_of_run hs.small (t := 1) (.add (by omega) (by omega) (ends_reg hs.rep rfl ?_ ?_ ?_)) (by omega)
    · regs [ne_eq]
    · regs [hz]; exact h3
    · intro i h1 h2; regs [ne_eq]
  | .op o es, l, r, A, H, s, ρ, env, v, H', w, ht, hs, he => by
    cases he with | @op _ _ _ vs _ _ H₁ _ m k h1 h2 h3 => ?_
    simp only [Tail] at ht
    obtain ⟨t, s₁, e1, e2, e3, e4, A₁, e5, e6, e7, e8, e9⟩ := lows_ok es ht (hs.le (by omega)) h1
    have hB := hs.room
    obtain ⟨t', s', f1, f2, A', f3, f4, f5, f6, f7⟩ := op_ok (B := B) h2 h3 (hs.ready.next e9 hs.high) e6 e7 (by omega)
    simp only [low]
    rw [e4] at f1
    exact ⟨_, _, .seq e1 f1, f1.small e2, .inl ⟨by omega, A', e5.trans f3, f4, f5, by omega,
      e9.trans f7 (Nat.le_refl _)⟩⟩
  | .call f es, l, r, A, H, s, ρ, env, v, H', w, ht, hs, he => by
    cases he with | @call _ _ _ vs g' _ _ H₁ _ m k h1 h2 h3 h4 => ?_
    simp only [Tail] at ht
    obtain ⟨t, s₁, e1, e2, e3, e4, A₁, e5, e6, e7, e8, e9⟩ := lows_ok es ht.1 (hs.le (by omega)) h1
    have hB := hs.room
    have ha := hs.above
    simp only [low]
    by_cases hf : f = self
    · subst hf
      cases hg.symm.trans h2
      rw [ite_eq_left rfl]
      obtain ⟨t', s₂, f1, f2, f3, f4, f5⟩ := moves_ok (lo := lo) (B := B) (r := r) (base := base) (by omega)
        hbase n (by omega) s₁ e2
      have hs₂ := f1.small e2
      have hl : l = true := by rcases ht.2 with h | h; omega; exact h.1
      have f6 : Ex lo B (.const (base + n) 1) s₂ 1 ⟨write s₂.reg (base + n) 1, s₂.mem⟩ :=
        .const (by omega) (by have := hs₂.reg 1; rw [hs₂.one] at this; exact this)
      have h3top : s₂.reg 3 = s₁.reg 3 := f5 3 (.inl (by omega))
      refine ⟨_, _, .seq e1 (.seq f1 f6), f6.small hs₂, .inr ⟨hl, vs, H₁, k, A₁, by omega, e5, ?_, ?_, by omega,
        fun i v hv => ?_, by regs [ne_eq], fun i h1 h2 => ?_, h4⟩⟩
      · regs [f3, h3top]; exact e6
      · regs [h3top]; omega
      · have := (List.getElem?_eq_some_iff.mp hv).1
        regs [f4 i (by omega)]; exact e7 i v hv
      · regs [ne_eq]; rw [f5 i (.inl h1)]; exact e9 i (by omega) h2
    · rw [ite_eq_right hf]
      have hf : f < self := by rcases ht.2 with h | h; exact h; exact absurd h.2 hf
      obtain ⟨t', s', f1, f2, A', f3, f4, f5, f6, f7⟩ := hdone f hf g' h2 r A₁ H₁ s₁ vs v H' k
        (hs.ready.next e9 hs.high) e2 e6 h3 e7 (by omega) h4
      exact ⟨_, _, .seq e1 f1, f1.small e2, .inl ⟨by omega, A', e5.trans f3, f4, f5, by omega,
        e9.trans f7 (Nat.le_refl _)⟩⟩
  | .ite c a b, l, r, A, H, s, ρ, env, v, H', w, ht, hs, he => by
    simp only [Tail] at ht
    have ha := hs.above
    simp only [low]
    cases he with
    | yes h1 h2 h3 =>
      obtain ⟨t, s₁, e1, e2, e3⟩ := low_ok c ht.1 (hs.le (by omega)) h1
      obtain ⟨e4, e5⟩ := e3.whole
      obtain ⟨A₁, e6, e7, e8, e9, e10⟩ := hs.next e5 e2 (w₁ := _) (Nat.le_of_succ_le (Nat.le_refl _))
      obtain ⟨t', s', f1, f2, f3⟩ := low_ok a ht.2.1 e10 h3
      refine ⟨_, _, .seq e1 (.yes ?_ f1), f2, f3.after e6 e8 e9 (by omega) (by omega) (by omega)⟩
      rw [e10.ready.zero]; exact (enc_test hlo e10.rep e7).mpr h2
    | no h1 h3 =>
      obtain ⟨t, s₁, e1, e2, e3⟩ := low_ok c ht.1 (hs.le (by omega)) h1
      obtain ⟨e4, e5⟩ := e3.whole
      obtain ⟨A₁, e6, e7, e8, e9, e10⟩ := hs.next e5 e2 (w₁ := _) (Nat.le_of_succ_le (Nat.le_refl _))
      obtain ⟨t', s', f1, f2, f3⟩ := low_ok b ht.2.2 e10 h3
      refine ⟨_, _, .seq e1 (.no ?_ f1), f2, f3.after e6 e8 e9 (by omega) (by omega) (by omega)⟩
      rw [e10.ready.zero]; exact fun h => (enc_test hlo e10.rep e7).mp h rfl
  | .ifThen c a, l, r, A, H, s, ρ, env, v, H', w, ht, hs, he => by
    simp only [Tail] at ht
    have ha := hs.above
    simp only [low]
    cases he with
    | then_ h1 h2 h3 =>
      obtain ⟨t, s₁, e1, e2, e3⟩ := low_ok c ht.1 (hs.le (by omega)) h1
      obtain ⟨e4, e5⟩ := e3.whole
      obtain ⟨A₁, e6, e7, e8, e9, e10⟩ := hs.next e5 e2 (w₁ := _) (Nat.le_of_succ_le (Nat.le_refl _))
      obtain ⟨t', s', f1, f2, f3⟩ := low_ok a ht.2 e10 h3
      refine ⟨_, _, .seq e1 (.yes ?_ f1), f2, f3.after e6 e8 e9 (by omega) (by omega) (by omega)⟩
      rw [e10.ready.zero]; exact (enc_test hlo e10.rep e7).mpr h2
    | not_ h1 =>
      obtain ⟨t, s₁, e1, e2, e3⟩ := low_ok c ht.1 (hs.le (by omega)) h1
      obtain ⟨e4, e5⟩ := e3.whole
      obtain ⟨A₁, e6, e7, e8, e9, e10⟩ := hs.next e5 e2 (w₁ := 0) (by omega)
      refine ⟨_, _, .seq e1 (.no ?_ .skip), e2, .inl ⟨by omega, e5.le (by omega)⟩⟩
      rw [e10.ready.zero]; exact fun h => (enc_test hlo e10.rep e7).mp h rfl
  | .bind _ e b, l, r, A, H, s, ρ, env, v, H', w, ht, hs, he => by
    simp only [Tail] at ht
    have ha := hs.above
    simp only [low]
    cases he with | @bind _ _ _ _ u _ _ H₁ _ m k h1 h3 => ?_
    obtain ⟨t, s₁, e1, e2, e3⟩ := low_ok e ht.1 (hs.le (by omega)) h1
    obtain ⟨e4, e5⟩ := e3.whole
    obtain ⟨A₁, e6, e7, e8, e9, e10⟩ := hs.next e5 e2 (w₁ := k) (by omega)
    have start : Start lo B K base n (r + 1) A₁ H₁ s₁ (ρ ++ [r]) (env ++ [u]) k := by
      refine ⟨⟨e10.ready.zero, e10.ready.one, e10.ready.shift, by have := hs.high; omega⟩, e2, by omega, e10.rep,
        by simp [hs.length], fun x v hx => ?_, e10.room⟩
      have hl := hs.length
      rw [List.getElem?_append] at hx
      split at hx
      · next h =>
        obtain ⟨a1, a2, a3⟩ := e10.held x v hx
        have : (ρ ++ [r]).getD x 0 = ρ.getD x 0 := by
          simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
        rw [this]; exact ⟨a1, by omega, a3⟩
      · next h =>
        have hx' := (List.getElem?_eq_some_iff.mp hx).1
        simp only [List.length_cons, List.length_nil] at hx'
        have hx0 : x = ρ.length := by omega
        subst hx0
        rw [hl, Nat.sub_self] at hx
        cases hx
        have : (ρ ++ [r]).getD ρ.length 0 = r := by simp [List.getD_eq_getElem?_getD]
        rw [this]; exact ⟨hs.high, by omega, e7⟩
    obtain ⟨t', s₂, f1, f2, f3⟩ := low_ok b ht.2 start h3
    have hr := f2.reg (r + 1)
    have hz := f2.zero
    have hhigh := hs.high
    have f4 : Ex lo B (move r (r + 1)) s₂ 1 ⟨write s₂.reg r (s₂.reg (r + 1) + s₂.reg 0), s₂.mem⟩ :=
      .add (by omega) (by omega)
    refine ⟨_, _, .seq e1 (.seq f1 f4), f4.small f2, Out.after e6 e8 e9 (by omega) (w₁ := k) (t₁ := t' + 1 - 6) ?_
      (by omega) (by omega)⟩
    rcases f3 with ⟨g1, A', g2, g3, g4, g5, g6⟩ | ⟨g0, vs, H₂, w₂, A', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    · refine .inl ⟨by omega, A', g2, ?_, ?_, ?_, fun i h1 h2 => ?_⟩
      · regs [ne_eq]; exact g3
      · regs [hz]; exact g4
      · regs [ne_eq]; exact g5
      · regs [ne_eq]; exact g6 i (by omega) h2
    · refine .inr ⟨g0, vs, H₂, w₂, A', by omega, g2, ?_, ?_, g5, fun i v hv => ?_, ?_, fun i h1 h2 => ?_, g9⟩
      · regs [ne_eq]; exact g3
      · regs [ne_eq]; exact g4
      · have := (List.getElem?_eq_some_iff.mp hv).1
        regs [ne_eq]; exact g6 i v hv
      · regs [ne_eq]; exact g7
      · regs [ne_eq]; exact g8 i h1 h2
  | .begin es, l, r, A, H, s, ρ, env, v, H', w, ht, hs, he => by
    simp only [Tail] at ht
    simp only [low]
    exact lowSeq_ok es ht hs he
theorem lows_ok : ∀ (es : List Expr) {r A H s ρ env vs H' w}, Tails self es →
    Start lo B K base n r A H s ρ env w → Ev p (Fits K) env (.many es) H vs H' w →
    ∃ t s', Ex lo B (lows done self base n es ρ r) s t s' ∧ Small B s' ∧ t + 5 * es.length ≤ 20 * w ∧
      vs.length = es.length ∧ ∃ A', A <+: A' ∧ Rep lo K A' H' s'.mem (s'.reg 3) ∧
        (∀ i v, vs[i]? = some v → Enc K A' v (s'.reg (r + i))) ∧ s'.reg 3 ≤ s.reg 3 + w ∧ Same r s s'
  | [], r, A, H, s, ρ, env, vs, H', w, _, hs, he => by
    cases he
    exact ⟨0, s, .skip, hs.small, by simp, rfl, A, List.prefix_rfl, hs.rep, by simp, by omega, fun _ _ _ => rfl⟩
  | e :: es, r, A, H, s, ρ, env, vs, H', w, ht, hs, he => by
    simp only [Tails] at ht
    cases he with | @cons _ _ _ v vs _ H₁ _ m k h1 h2 => ?_
    obtain ⟨t, s₁, e1, e2, e3⟩ := low_ok e ht.1 (hs.le (by omega)) h1
    obtain ⟨e4, e5⟩ := e3.whole
    obtain ⟨A₁, e6, e7, e8, e9, e10⟩ := hs.next e5 e2 (w₁ := k) (by omega)
    have hhigh := hs.high
    have habove := hs.above
    have start : Start lo B K base n (r + 1) A₁ H₁ s₁ ρ env k :=
      { e10 with
        ready := ⟨e10.ready.zero, e10.ready.one, e10.ready.shift, by omega⟩
        above := by omega
        held := fun x v hx => by
          obtain ⟨a1, a2, a3⟩ := e10.held x v hx; exact ⟨a1, by omega, a3⟩ }
    obtain ⟨t', s', f1, f2, f3, f4, A', f5, f6, f7, f8, f9⟩ := lows_ok es ht.2 start h2
    refine ⟨_, _, .seq e1 f1, f2, by rw [List.length_cons]; omega, by simp [f4], A', e6.trans f5, f6,
      fun i v' hv => ?_, by omega, e9.trans f9 (by omega)⟩
    obtain _ | i := i
    · cases hv
      rw [Nat.add_zero, f9 r (by omega) (by omega)]; exact e7.grow f5
    · rw [show r + (i + 1) = r + 1 + i by omega]; exact f7 i v' (by simpa using hv)
theorem lowSeq_ok : ∀ (es : List Expr) {l r A H s ρ env v H' w}, TailSeq self l es →
    Start lo B K base n r A H s ρ env w → Ev p (Fits K) env (.one (.begin es)) H [v] H' w →
    ∃ t s', Ex lo B (lowSeq done self base n es ρ r) s t s' ∧ Small B s' ∧
      Out p lo K base n g.body l r A s v H' w t s'
  | [], l, r, A, H, s, ρ, env, v, H', w, _, _, he => by cases he
  | [e], l, r, A, H, s, ρ, env, v, H', w, ht, hs, he => by
    simp only [TailSeq] at ht
    have ha := hs.above
    cases he with | last h1 => ?_
    obtain ⟨t, s₁, e1, e2, e3⟩ := low_ok e ht (hs.le (by omega)) h1
    simp only [lowSeq]
    exact ⟨t, s₁, e1, e2, e3.after (w₀ := 0) List.prefix_rfl (Nat.le_refl _) (fun _ _ _ => rfl) (by omega) (by omega)
      (by omega)⟩
  | e :: e' :: es, l, r, A, H, s, ρ, env, v, H', w, ht, hs, he => by
    simp only [TailSeq] at ht
    have ha := hs.above
    cases he with | begin h1 h3 => ?_
    obtain ⟨t, s₁, e1, e2, e3⟩ := low_ok e ht.1 (hs.le (by omega)) h1
    obtain ⟨e4, e5⟩ := e3.whole
    obtain ⟨A₁, e6, e7, e8, e9, e10⟩ := hs.next e5 e2 (w₁ := _) (Nat.le_of_succ_le (Nat.le_refl _))
    obtain ⟨t', s', f1, f2, f3⟩ := lowSeq_ok (e' :: es) ht.2 e10 h3
    simp only [lowSeq]
    exact ⟨_, _, .seq e1 f1, f2, f3.after e6 e8 e9 (by omega) (by omega) (by omega)⟩
end
end
end
end BetterBound.Machines
