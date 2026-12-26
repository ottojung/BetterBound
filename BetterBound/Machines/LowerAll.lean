import BetterBound.Machines.Lower
/-!
# Whole procedures as commands
-/
namespace BetterBound.Machines

section
variable {p : Program} {lo B K : Nat} {done : Nat → Nat → Cmd} {self : Nat} {g : Proc}

theorem getD_range' {a n x : Nat} (h : x < n) : (List.range' a n).getD x 0 = a + x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range' (by omega)]; simp

/-- The loop of a procedure. -/
theorem loop_ok (hlo : 0 < lo) (hg : p[self]? = some g) (hdone : ∀ f, f < self → Calling p lo B K (done f) f)
    (ht : Tail self true g.body) {base n : Nat} (hbase : 5 ≤ base) (hn : n = g.params.length) {v : Val} {H' : Heap} :
    ∀ w vs A H s, Ready K base s → Small B s → Rep lo K A H s.mem (s.reg 3) → vs.length = n →
      (∀ i v, vs[i]? = some v → Enc K A v (s.reg (base + i))) → s.reg (base + n) = 1 →
      s.reg 3 + w + 4 * K ≤ B → Ev p (Fits K) vs (.one g.body) H [v] H' w →
      Run lo B (.while 0 (base + n) (.seq (.const (base + n) 0)
        (low done self base n g.body (List.range' base n) (base + n + 1)))) s (20 * w) fun s' =>
        ∃ A', A <+: A' ∧ Rep lo K A' H' s'.mem (s'.reg 3) ∧ Enc K A' v (s'.reg (base + n + 1)) ∧
          s'.reg 3 ≤ s.reg 3 + w ∧ Same base s s' := by
  intro w
  induction w using Nat.strongRecOn with | _ w ih => ?_
  intro vs A H s hr hs hrep hl hv hflag hB he
  have hz := hs.zero
  let s₀ : Store := ⟨write s.reg (base + n) 0, s.mem⟩
  have e0 : Ex lo B (.const (base + n) 0) s 1 s₀ := .const (by omega) (by omega)
  have hs₀ := e0.small hs
  have same₀ : Same base s s₀ := fun i h1 h2 => by simp only [s₀]; regs [ne_eq]
  have top₀ : s₀.reg 3 = s.reg 3 := same₀ 3 (by omega) |> fun _ => by simp only [s₀]; regs [ne_eq]
  have start : Start lo B K base n (base + n + 1) A H s₀ (List.range' base n) vs w := by
    refine ⟨⟨hs₀.zero, hs₀.one, by rw [same₀ 4 (by omega) (by omega)]; exact hr.shift, by omega⟩, hs₀,
      by omega, by rw [top₀]; exact hrep, by simp [hl], fun x v hx => ?_, by omega⟩
    have hx' := (List.getElem?_eq_some_iff.mp hx).1
    rw [getD_range' (by omega)]
    refine ⟨by omega, by omega, ?_⟩
    simp only [s₀]; regs [ne_eq]; exact hv x v hx
  obtain ⟨t, s₁, f1, f2, f3⟩ := low_ok hlo hbase hg hn hdone g.body ht start he
  have hz₁ := f2.zero
  rcases f3 with ⟨g1, A', g2, g3, g4, g5, g6⟩ | ⟨g0, us, H₂, w₂, A', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  · have hf : s₁.reg (base + n) = 0 := by rw [g6 _ (by omega) (by omega)]; simp only [s₀, write_same]
    exact ⟨_, _, .loop (by omega) (.seq e0 f1) (.stop (by omega)), by omega, A', g2, g3, g4, by omega,
      same₀.trans g6 (by omega)⟩
  · obtain ⟨t', s₂, k1, k2, A'', k3, k4, k5, k6, k7⟩ := ih w₂ (by omega) us A' H₂ s₁
      (hr.next (same₀.trans g8 (Nat.le_refl _)) hbase) f2 g3 g5 g6 g7 (by omega) g9
    exact ⟨_, _, .loop (by omega) (.seq e0 f1) k1, by omega, A'', g2.trans k3, k4, k5, by omega,
      (same₀.trans g8 (Nat.le_refl _)).trans k7 (Nat.le_refl _)⟩

theorem lowProc_ok (hlo : 0 < lo) (hg : p[self]? = some g) (hdone : ∀ f, f < self → Calling p lo B K (done f) f)
    (ht : Tail self true g.body) : Calling p lo B K (lowProc done self g) self := by
  intro g' hg' r A H s vs v H' w hr hs hrep hl hv hB he
  cases hg.symm.trans hg'
  have hr5 := hr.high
  have h1 := hs.reg 1
  rw [hs.one] at h1
  let n := g.params.length
  let s₀ : Store := ⟨write s.reg (r + n) 1, s.mem⟩
  have e0 : Ex lo B (.const (r + n) 1) s 1 s₀ := .const (by omega) h1
  have hs₀ := e0.small hs
  have same₀ : Same r s s₀ := fun i h1 h2 => by simp only [s₀]; regs [ne_eq]
  have top₀ : s₀.reg 3 = s.reg 3 := by simp only [s₀]; regs [ne_eq]
  obtain ⟨t', s₂, k1, k2, A'', k3, k4, k5, k6, k7⟩ := loop_ok hlo hg hdone ht hr5 rfl w vs A H s₀
    (hr.next same₀ hr5) hs₀ (by rw [top₀]; exact hrep) hl (fun i v hv' => by
      have := (List.getElem?_eq_some_iff.mp hv').1
      simp only [s₀]; regs [ne_eq]; exact hv i v hv') (write_same _ _ _) (by omega) he
  have hs₂ := k1.small hs₀
  have hz₂ := hs₂.zero
  have hb := hs₂.reg (r + n + 1)
  refine ⟨_, _, .seq e0 (.seq k1 (.add (by omega) (by change s₂.reg (r + n + 1) + _ ≤ _; omega))), by omega,
    A'', k3, ?_, ?_, ?_, fun i h1 h2 => ?_⟩
  · regs [ne_eq]; exact k4
  · regs [hz₂]; exact k5
  · regs [ne_eq]; omega
  · regs [ne_eq]; exact same₀.trans k7 (Nat.le_refl _) i h1 h2

/-- **The commands for a program do what it does.** -/
theorem lowAll_ok (hlo : 0 < lo) (hv : ∀ f g, p[f]? = some g → Tail f true g.body) :
    ∀ k f, f < k → Calling p lo B K (lowAll p k f) f := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro f hf
    by_cases h : f = k
    · subst h
      intro g hg
      have : lowAll p (f + 1) f = lowProc (lowAll p f) f g := by funext base; simp [lowAll, hg]
      rw [this]; exact lowProc_ok hlo hg ih (hv f g hg) g hg
    · have : lowAll p (k + 1) f = lowAll p k f := by funext base; simp [lowAll, h]
      rw [this]; exact ih f (by omega)
end

/-! ## Which registers are used -/

/-- The command names no register from some number on, and never register 2. -/
def Cmd.Tame (c : Cmd) : Prop := ∃ L, ∀ lo, L ≤ lo → c.Fine lo

theorem Cmd.Tame.seq {a b : Cmd} (ha : a.Tame) (hb : b.Tame) : (Cmd.seq a b).Tame := by
  obtain ⟨L, h1⟩ := ha; obtain ⟨L', h2⟩ := hb
  exact ⟨max L L', fun lo h => ⟨h1 lo (by omega), h2 lo (by omega)⟩⟩

theorem Cmd.Tame.ifLess {i j : Nat} {a b : Cmd} (hi : i ≠ 2) (hj : j ≠ 2) (ha : a.Tame) (hb : b.Tame) :
    (Cmd.ifLess i j a b).Tame := by
  obtain ⟨L, h1⟩ := ha; obtain ⟨L', h2⟩ := hb
  exact ⟨max (max L L') (max i j + 1), fun lo h =>
    ⟨⟨by omega, hi⟩, ⟨by omega, hj⟩, h1 lo (by omega), h2 lo (by omega)⟩⟩

theorem Cmd.Tame.while {i j : Nat} {a : Cmd} (hi : i ≠ 2) (hj : j ≠ 2) (ha : a.Tame) :
    (Cmd.while i j a).Tame := by
  obtain ⟨L, h1⟩ := ha
  exact ⟨max L (max i j + 1), fun lo h => ⟨⟨by omega, hi⟩, ⟨by omega, hj⟩, h1 lo (by omega)⟩⟩

theorem Cmd.Tame.skip : Cmd.skip.Tame := ⟨0, fun _ _ => trivial⟩
theorem Cmd.Tame.const {i c : Nat} (hi : i ≠ 2) : (Cmd.const i c).Tame := ⟨i + 1, fun lo h => ⟨by omega, hi⟩⟩
theorem Cmd.Tame.add {i j k : Nat} (hi : i ≠ 2) (hj : j ≠ 2) (hk : k ≠ 2) : (Cmd.add i j k).Tame :=
  ⟨max i (max j k) + 1, fun lo h => ⟨⟨by omega, hi⟩, ⟨by omega, hj⟩, ⟨by omega, hk⟩⟩⟩
theorem Cmd.Tame.sub {i j k : Nat} (hi : i ≠ 2) (hj : j ≠ 2) (hk : k ≠ 2) : (Cmd.sub i j k).Tame :=
  ⟨max i (max j k) + 1, fun lo h => ⟨⟨by omega, hi⟩, ⟨by omega, hj⟩, ⟨by omega, hk⟩⟩⟩
theorem Cmd.Tame.load {i j : Nat} (hi : i ≠ 2) (hj : j ≠ 2) : (Cmd.load i j).Tame :=
  ⟨max i j + 1, fun lo h => ⟨⟨by omega, hi⟩, ⟨by omega, hj⟩⟩⟩
theorem Cmd.Tame.store {i j : Nat} (hi : i ≠ 2) (hj : j ≠ 2) : (Cmd.store i j).Tame :=
  ⟨max i j + 1, fun lo h => ⟨⟨by omega, hi⟩, ⟨by omega, hj⟩⟩⟩

/-- Go through a command. -/
macro "tame" : tactic => `(tactic| (repeat' first
  | assumption
  | exact Cmd.Tame.skip
  | apply Cmd.Tame.seq
  | apply Cmd.Tame.ifLess
  | apply Cmd.Tame.while
  | apply Cmd.Tame.const
  | apply Cmd.Tame.add
  | apply Cmd.Tame.sub
  | apply Cmd.Tame.load
  | apply Cmd.Tame.store
  | omega))

theorem tame_putCells : ∀ n r, 5 ≤ r → (putCells r n).Tame
  | 0, _, _ => .skip
  | n + 1, r, h => by have := tame_putCells n (r + 1) (by omega); simp only [putCells]; tame

theorem tame_moves {base r : Nat} (h : 5 ≤ base) (h' : 5 ≤ r) : ∀ n, (moves base r n).Tame
  | 0 => .skip
  | n + 1 => by have := tame_moves h h' n; simp only [moves, move]; tame

theorem tame_op {r : Nat} (h : 5 ≤ r) (o : Op) (n : Nat) : (opCmd r o n).Tame := by
  have := tame_putCells n r h
  cases o <;> simp only [opCmd, Cmd.all, move] <;> tame

section
variable {done : Nat → Nat → Cmd} {self base n : Nat} (hd : ∀ f r, 5 ≤ r → (done f r).Tame) (hb : 5 ≤ base)
include hd hb
set_option linter.unusedSectionVars false

mutual
theorem tame_low : ∀ (e : Expr) (ρ r), (∀ x, ρ.getD x 0 ≠ 2) → 5 ≤ r → (low done self base n e ρ r).Tame
  | .int _, _, _, _, _ => by simp only [low]; split <;> tame
  | .bool _, _, _, _, _ => by simp only [low]; tame
  | .var x, _, _, h, _ => by have := h x; simp only [low, move]; tame
  | .op o es, ρ, r, h, hr => by
    have h1 := tame_lows es ρ r h hr; have h2 := tame_op hr o es.length; simp only [low]; tame
  | .call f es, ρ, r, h, hr => by
    have h1 := tame_lows es ρ r h hr; have h2 := hd f r hr; have h3 := tame_moves hb hr n
    simp only [low]; split <;> tame
  | .ite c a b, ρ, r, h, hr => by
    have h1 := tame_low c ρ r h hr; have h2 := tame_low a ρ r h hr; have h3 := tame_low b ρ r h hr
    simp only [low]; tame
  | .ifThen c a, ρ, r, h, hr => by
    have h1 := tame_low c ρ r h hr; have h2 := tame_low a ρ r h hr; simp only [low]; tame
  | .bind _ e b, ρ, r, h, hr => by
    have h1 := tame_low e ρ r h hr
    have h2 := tame_low b (ρ ++ [r]) (r + 1) (fun x => by
      have := h x
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append] at this ⊢
      split
      · exact this
      · cases x - ρ.length <;> simp; omega) (by omega)
    simp only [low, move]; tame
  | .begin es, ρ, r, h, hr => by simp only [low]; exact tame_lowSeq es ρ r h hr
theorem tame_lows : ∀ (es : List Expr) (ρ r), (∀ x, ρ.getD x 0 ≠ 2) → 5 ≤ r →
    (lows done self base n es ρ r).Tame
  | [], _, _, _, _ => .skip
  | e :: es, ρ, r, h, hr => by
    have h1 := tame_low e ρ r h hr; have h2 := tame_lows es ρ (r + 1) h (by omega); simp only [lows]; tame
theorem tame_lowSeq : ∀ (es : List Expr) (ρ r), (∀ x, ρ.getD x 0 ≠ 2) → 5 ≤ r →
    (lowSeq done self base n es ρ r).Tame
  | [], _, _, _, _ => .skip
  | [e], ρ, r, h, hr => by simp only [lowSeq]; exact tame_low e ρ r h hr
  | e :: e' :: es, ρ, r, h, hr => by
    have h1 := tame_low e ρ r h hr; have h2 := tame_lowSeq (e' :: es) ρ r h hr; simp only [lowSeq]; tame
end
end

theorem tame_lowAll (p : Program) : ∀ k f r, 5 ≤ r → (lowAll p k f r).Tame
  | 0, _, _, _ => .skip
  | k + 1, f, r, hr => by
    simp only [lowAll]
    split
    · split
      · next g _ =>
        have h1 := tame_low (self := k) (base := r) (n := g.params.length) (tame_lowAll p k) hr g.body
          (List.range' r g.params.length) (r + g.params.length + 1) (fun x => by
            by_cases h : x < g.params.length
            · rw [getD_range' h]; omega
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; simp) (by omega)
        simp only [lowProc, move]; tame
      · exact .skip
    · exact tame_lowAll p k f r hr

end BetterBound.Machines
