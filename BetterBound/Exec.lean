import BetterBound.SchemeSyntax

/-!
# Following a program step by step in a proof

A proof about a program can follow it one form at a time, the way a person reads
it, and let Lean do the bookkeeping. This file has the rules and
`BetterBound.ExecTactic` has the tactic `wp` that applies them. It uses only
Lean's core library.

* `Env` is what a proof knows at one point of a run: the values of the program's
  variables, as a list in register order, the cells of its vectors, and an upper
  bound on the steps paid so far.
* `WP c Q R e` says: from any state that `e` describes, `c` runs without a fault
  to a state described by some `e'`, with `Q e'` if it ends at its end and
  `R e'` if it ends by calling the procedure it is in again.
* Each rule turns `WP` of a form into `WP` of what is left to do. The steps are
  the ones `Lang.BigK` proves about the machine code, so nothing here is
  trusted.
* `WP.loop` unfolds one round of a procedure that calls itself. A proof about a
  loop is an ordinary induction on the number of rounds left.
* `Program.runs` turns `WP` of a whole program into a halting run on the
  machine.

Numbers that are never negative are written `N k` with `k : Nat`, and the bit in
cell `i` of `cs` is the number `bit cs i`, so that goals stay about natural
numbers, where `omega` can help.
-/

namespace BetterBound.Exec

open BetterBound BetterBound.Lang

/-- A register holding the number `k`, 0 or more. -/
abbrev N (k : Nat) : Val := .num (k : Int)

/-- Cell `i` of `cs` as the number 0 or 1 (0 outside the vector). -/
def bit (cs : List Bool) (i : Nat) : Nat := if cs.getD i false = true then 1 else 0

theorem bit_le (cs : List Bool) (i : Nat) : bit cs i ≤ 1 := by unfold bit; split <;> omega

theorem bit_eq_one {cs : List Bool} {i : Nat} : bit cs i = 1 ↔ cs[i]? = some true := by
  unfold bit; rw [List.getD_eq_getElem?_getD]; cases h : cs[i]? with
  | none => simp
  | some b => cases b <;> simp

theorem bit_eq_zero {cs : List Bool} {i : Nat} : bit cs i = 0 ↔ cs[i]? ≠ some true := by
  rw [Ne, ← bit_eq_one]; have := bit_le cs i; omega

theorem bit_of_getElem? {cs : List Bool} {i : Nat} {b : Bool} (h : cs[i]? = some b) :
    bit cs i = if b = true then 1 else 0 := by
  unfold bit; rw [List.getD_eq_getElem?_getD, h]; rfl

theorem bit_set {cs : List Bool} {k : Nat} (hk : k < cs.length) (b : Bool) (i : Nat) :
    bit (cs.set k b) i = if k = i then (if b = true then 1 else 0) else bit cs i := by
  simp only [bit, List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · subst k; simp
  · rfl

theorem bit_replicate (n i : Nat) : bit (List.replicate n false) i = 0 := by
  simp only [bit, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

/-- What the next cell of a row is, when the rest of the row starts with `b`. -/
theorem drop_cons {x y : List Bool} {i : Nat} {b : Bool} (h : x.drop i = b :: y) :
    bit x i = (if b = true then 1 else 0) ∧ x.drop (i + 1) = y ∧ i < x.length := by
  have hi : i < x.length := by
    rcases Nat.lt_or_ge i x.length with h' | h'
    · exact h'
    · rw [List.drop_eq_nil_of_le h'] at h; cases h
  rw [List.drop_eq_getElem_cons hi] at h
  injection h with h1 h2
  exact ⟨bit_of_getElem? (by rw [List.getElem?_eq_getElem hi, h1]), h2, hi⟩

/-- What a proof knows at one point of a run. -/
structure Env where
  regs : List Val
  heap : List (List Bool)
  steps : Nat

/-- `s` is running, and it is as `e` says. Registers that `e` does not list can
hold anything. -/
structure Rep (e : Env) (s : State) : Prop where
  status : s.status = .running
  regs : ∀ r v, e.regs[r]? = some v → s.regs r = v
  heap : s.heap = e.heap
  steps : s.steps ≤ e.steps

/-- From any state that `e` describes, `c` runs without a fault, and ends as `Q`
says at its end or as `R` says at a call of the procedure it is in. -/
def WP (c : Stmt) (Q R : Env → Prop) (e : Env) : Prop :=
  ∀ s, Rep e s → ∃ t k e', BigK c s t k ∧ Rep e' t ∧ (if k then R e' else Q e')

/-- `Q` after one more step. -/
def Tick (Q : Env → Prop) (e : Env) : Prop := Q ⟨e.regs, e.heap, e.steps + 1⟩

section Rules

variable {c a b : Stmt} {Q R : Env → Prop} {regs regs' : List Val} {heap heap' : List (List Bool)}
  {st st' : Nat}

/-- Paying fewer steps than allowed is fine. -/
theorem WP.weaken (h : st ≤ st') (hw : WP c Q R ⟨regs, heap, st'⟩) : WP c Q R ⟨regs, heap, st⟩ :=
  fun s hs => hw s ⟨hs.1, hs.2, hs.3, Nat.le_trans hs.4 h⟩

/-- A stronger ending will do. -/
theorem WP.mono {Q' R' : Env → Prop} {e : Env} (hQ : ∀ e, Q' e → Q e) (hR : ∀ e, R' e → R e)
    (hw : WP c Q' R' e) : WP c Q R e := by
  intro s hs
  obtain ⟨t, k, e', h1, h2, h3⟩ := hw s hs
  refine ⟨t, k, e', h1, h2, ?_⟩
  cases k
  · exact hQ _ (by simpa using h3)
  · exact hR _ (by simpa using h3)

theorem WP.skip (h : Q ⟨regs, heap, st⟩) : WP .skip Q R ⟨regs, heap, st⟩ :=
  fun s hs => ⟨s, false, _, BigK.skip s, hs, by simpa using h⟩

theorem WP.seq (h : WP a (WP b Q R) R ⟨regs, heap, st⟩) : WP (.seq a b) Q R ⟨regs, heap, st⟩ := by
  intro s hs
  obtain ⟨t, k, e', h1, h2, h3⟩ := h s hs
  cases k with
  | false =>
    obtain ⟨t', k', e'', h1', h2', h3'⟩ := (by simpa using h3 : WP b Q R e') t h2
    exact ⟨t', k', e'', BigK.seq h1 h1', h2', h3'⟩
  | true => exact ⟨t, true, e', BigK.seq_again h1, h2, h3⟩

theorem Rep.tick {e : Env} {s : State} (h : Rep e s) (n : Nat) :
    Rep ⟨e.regs, e.heap, e.steps + n⟩ (tick s n) :=
  ⟨h.1, h.2, h.3, by simpa using h.4⟩

theorem WP.again (hst : st + 1 = st') (h : R ⟨regs, heap, st'⟩) :
    WP .again Q R ⟨regs, heap, st⟩ := by
  subst hst
  exact fun s hs => ⟨_, true, _, BigK.again s hs.1, hs.tick 1, by simpa using h⟩

/-- One round of a procedure that calls itself. -/
theorem WP.loop {e : Env} (h : WP c Q (WP (.fix c) Q R) e) : WP (.fix c) Q R e := by
  intro s hs
  obtain ⟨t, k, e', h1, h2, h3⟩ := h s hs
  cases k with
  | false => exact ⟨t, false, e', BigK.fix_done h1, h2, h3⟩
  | true =>
    obtain ⟨t', k', e'', h1', h2', h3'⟩ := (by simpa using h3 : WP (.fix c) Q R e') t h2
    cases h1' with
    | fix_done h => exact ⟨t', false, e'', BigK.fix_again h1 (BigK.fix_done h), h2', h3'⟩
    | fix_again h h' => exact ⟨t', false, e'', BigK.fix_again h1 (BigK.fix_again h h'), h2', h3'⟩

section Ite

variable {x y : Reg} {m n : Nat}

theorem WP.ite_eq (hx : regs[x]? = some (N m)) (hy : regs[y]? = some (N n)) (hst : st + 1 = st')
    (ht : m = n → WP a Q R ⟨regs, heap, st'⟩) (he : m ≠ n → WP b (Tick Q) R ⟨regs, heap, st'⟩) :
    WP (.ite (.eq x y) a b) Q R ⟨regs, heap, st⟩ := by
  subst hst
  intro s hs
  have hx' := hs.2 x _ hx
  have hy' := hs.2 y _ hy
  by_cases h : m = n
  · obtain ⟨t, k, e', h1, h2, h3⟩ := ht h _ (hs.tick 1)
    exact ⟨t, k, e', BigK.ite_eq_true hx' hy' (by omega) h1, h2, h3⟩
  · obtain ⟨t, k, e', h1, h2, h3⟩ := he h _ (hs.tick 1)
    have := BigK.ite_eq_false (t := a) hx' hy' (by omega) h1
    cases k with
    | false => exact ⟨_, false, _, this, h2.tick 1, by simpa [Tick] using h3⟩
    | true => exact ⟨_, true, _, this, h2, h3⟩

theorem WP.ite_ne (hx : regs[x]? = some (N m)) (hy : regs[y]? = some (N n)) (hst : st + 1 = st')
    (ht : m ≠ n → WP a (Tick Q) R ⟨regs, heap, st'⟩) (he : m = n → WP b Q R ⟨regs, heap, st'⟩) :
    WP (.ite (.ne x y) a b) Q R ⟨regs, heap, st⟩ := by
  subst hst
  intro s hs
  have hx' := hs.2 x _ hx
  have hy' := hs.2 y _ hy
  by_cases h : m = n
  · obtain ⟨t, k, e', h1, h2, h3⟩ := he h _ (hs.tick 1)
    exact ⟨t, k, e', BigK.ite_ne_false hx' hy' (by omega) h1, h2, h3⟩
  · obtain ⟨t, k, e', h1, h2, h3⟩ := ht h _ (hs.tick 1)
    have := BigK.ite_ne_true (e := b) hx' hy' (by omega) h1
    cases k with
    | false => exact ⟨_, false, _, this, h2.tick 1, by simpa [Tick] using h3⟩
    | true => exact ⟨_, true, _, this, h2, h3⟩

/-- `ite_eq` for numbers that may be negative. -/
theorem WP.ite_eq_int {m n : Int} (hx : regs[x]? = some (.num m)) (hy : regs[y]? = some (.num n))
    (hst : st + 1 = st')
    (ht : m = n → WP a Q R ⟨regs, heap, st'⟩) (he : m ≠ n → WP b (Tick Q) R ⟨regs, heap, st'⟩) :
    WP (.ite (.eq x y) a b) Q R ⟨regs, heap, st⟩ := by
  subst hst
  intro s hs
  have hx' := hs.2 x _ hx
  have hy' := hs.2 y _ hy
  by_cases h : m = n
  · obtain ⟨t, k, e', h1, h2, h3⟩ := ht h _ (hs.tick 1)
    exact ⟨t, k, e', BigK.ite_eq_true hx' hy' h h1, h2, h3⟩
  · obtain ⟨t, k, e', h1, h2, h3⟩ := he h _ (hs.tick 1)
    have := BigK.ite_eq_false (t := a) hx' hy' h h1
    cases k with
    | false => exact ⟨_, false, _, this, h2.tick 1, by simpa [Tick] using h3⟩
    | true => exact ⟨_, true, _, this, h2, h3⟩

theorem WP.ite_ne_int {m n : Int} (hx : regs[x]? = some (.num m)) (hy : regs[y]? = some (.num n))
    (hst : st + 1 = st')
    (ht : m ≠ n → WP a (Tick Q) R ⟨regs, heap, st'⟩) (he : m = n → WP b Q R ⟨regs, heap, st'⟩) :
    WP (.ite (.ne x y) a b) Q R ⟨regs, heap, st⟩ := by
  subst hst
  intro s hs
  have hx' := hs.2 x _ hx
  have hy' := hs.2 y _ hy
  by_cases h : m = n
  · obtain ⟨t, k, e', h1, h2, h3⟩ := he h _ (hs.tick 1)
    exact ⟨t, k, e', BigK.ite_ne_false hx' hy' h h1, h2, h3⟩
  · obtain ⟨t, k, e', h1, h2, h3⟩ := ht h _ (hs.tick 1)
    have := BigK.ite_ne_true (e := b) hx' hy' h h1
    cases k with
    | false => exact ⟨_, false, _, this, h2.tick 1, by simpa [Tick] using h3⟩
    | true => exact ⟨_, true, _, this, h2, h3⟩

end Ite

/-! ## Operations -/

theorem rep_set {regs : List Val} {f : Reg → Val} (h : ∀ r v, regs[r]? = some v → f r = v)
    (d : Reg) (v : Val) : ∀ r w, (regs.set d v)[r]? = some w → setReg f d v r = w := by
  intro r w hw
  rw [List.getElem?_set] at hw
  unfold setReg
  by_cases hd : d = r
  · subst hd
    simp only [ite_true] at hw ⊢
    split at hw
    · exact Option.some.inj hw
    · cases hw
  · rw [ite_eq_right hd] at hw
    rw [ite_eq_right (fun h => hd h.symm)]
    exact h r w hw

/-- An operation whose effect is to put `v` into `d`. -/
theorem WP.op_put {o : Op} {d : Reg} {v : Val} {n : Nat}
    (ho : ∀ s, Rep ⟨regs, heap, st⟩ s → (exec o.instr s).status = .running ∧
      (exec o.instr s).regs = setReg s.regs d v ∧ (exec o.instr s).heap = heap' ∧
      (exec o.instr s).steps = s.steps + n)
    (hr : regs.set d v = regs') (hst : st + n = st') (h : Q ⟨regs', heap', st'⟩) :
    WP (.op o) Q R ⟨regs, heap, st⟩ := by
  subst hr hst
  intro s hs
  obtain ⟨h1, h2, h3, h4⟩ := ho s hs
  refine ⟨_, false, _, BigK.op o s h1, ⟨h1, ?_, h3, ?_⟩, by simpa using h⟩
  · rw [h2]; exact rep_set hs.2 d v
  · have := hs.4; simp only at this ⊢; omega

theorem WP.const {d n : Nat} (hr : regs.set d (N n) = regs') (hst : st + 1 = st')
    (h : Q ⟨regs', heap, st'⟩) : WP (.op (.const d n)) Q R ⟨regs, heap, st⟩ :=
  WP.op_put (fun s hs => by simp [exec, State.next, hs.1, hs.3]) hr hst h

theorem WP.inc {r k k' : Nat} (h0 : regs[r]? = some (N k)) (hk : k + 1 = k')
    (hr : regs.set r (N k') = regs') (hst : st + 1 = st') (h : Q ⟨regs', heap, st'⟩) :
    WP (.op (.inc r)) Q R ⟨regs, heap, st⟩ := by
  subst hk
  exact WP.op_put (fun s hs => by
    simp [exec, State.next, hs.1, hs.3, hs.2 r _ h0, N, Int.natCast_add]) hr hst h

theorem WP.inc_int {r : Nat} {k : Int} (h0 : regs[r]? = some (.num k))
    (hr : regs.set r (.num (k + 1)) = regs') (hst : st + 1 = st') (h : Q ⟨regs', heap, st'⟩) :
    WP (.op (.inc r)) Q R ⟨regs, heap, st⟩ :=
  WP.op_put (fun s hs => by simp [exec, State.next, hs.1, hs.3, hs.2 r _ h0]) hr hst h

theorem WP.dec {r k k' : Nat} (h0 : regs[r]? = some (N k)) (hk : k = k' + 1)
    (hr : regs.set r (N k') = regs') (hst : st + 1 = st') (h : Q ⟨regs', heap, st'⟩) :
    WP (.op (.dec r)) Q R ⟨regs, heap, st⟩ := by
  subst hk
  exact WP.op_put (fun s hs => by
    simp [exec, State.next, hs.1, hs.3, hs.2 r _ h0]) hr hst h

theorem WP.dec_pos {r k : Nat} (h0 : regs[r]? = some (N k)) (hk : 0 < k)
    (hr : regs.set r (N (k - 1)) = regs') (hst : st + 1 = st') (h : Q ⟨regs', heap, st'⟩) :
    WP (.op (.dec r)) Q R ⟨regs, heap, st⟩ :=
  WP.dec h0 (by omega) hr hst h

theorem WP.dec_int {r : Nat} {k : Int} (h0 : regs[r]? = some (.num k))
    (hr : regs.set r (.num (k - 1)) = regs') (hst : st + 1 = st') (h : Q ⟨regs', heap, st'⟩) :
    WP (.op (.dec r)) Q R ⟨regs, heap, st⟩ :=
  WP.op_put (fun s hs => by simp [exec, State.next, hs.1, hs.3, hs.2 r _ h0]) hr hst h

theorem WP.copy {d r : Nat} {v : Val} (h0 : regs[r]? = some v)
    (hr : regs.set d v = regs') (hst : st + 1 = st') (h : Q ⟨regs', heap, st'⟩) :
    WP (.op (.copy d r)) Q R ⟨regs, heap, st⟩ :=
  WP.op_put (fun s hs => by simp [exec, State.next, hs.1, hs.3, hs.2 r _ h0]) hr hst h

theorem WP.mkvec {d l k id : Nat} (h0 : regs[l]? = some (N k)) (hid : heap.length = id)
    (hh : heap ++ [List.replicate k false] = heap')
    (hr : regs.set d (.vec id) = regs') (hst : st + (1 + 2 * k) = st') (h : Q ⟨regs', heap', st'⟩) :
    WP (.op (.mkvec d l)) Q R ⟨regs, heap, st⟩ := by
  subst hid hh
  exact WP.op_put (fun s hs => by simp [exec, State.next, hs.1, hs.3, hs.2 l _ h0]) hr hst h

theorem WP.read {d v i id k : Nat} {cs : List Bool} (h0 : regs[v]? = some (.vec id))
    (h1 : heap[id]? = some cs) (h2 : regs[i]? = some (N k)) (hk : k < cs.length)
    (hr : regs.set d (N (bit cs k)) = regs') (hst : st + 1 = st') (h : Q ⟨regs', heap, st'⟩) :
    WP (.op (.read d v i)) Q R ⟨regs, heap, st⟩ := by
  refine WP.op_put (fun s hs => ?_) hr hst h
  have hh : s.heap[id]? = some cs := by rw [hs.3]; exact h1
  have hb : N (bit cs k) = .num (if cs[k] then 1 else 0) := by
    simp only [N, bit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    split <;> rfl
  simp only [hb]
  simp [exec, State.cells?, State.next, hs.1, hs.3, hs.2 v _ h0, hs.2 i _ h2, h1, hk]

/-- Writing changes no register, so `d` is any register that keeps its value. -/
theorem WP.write {v i r id k x : Nat} {cs : List Bool} {y : Bool} (h0 : regs[v]? = some (.vec id))
    (h1 : heap[id]? = some cs) (h2 : regs[i]? = some (N k)) (h3 : regs[r]? = some (N x))
    (hk : k < cs.length) (hx : x ≤ 1) (hy : decide (x = 1) = y)
    (hh : heap.set id (cs.set k y) = heap') (hst : st + 1 = st') (h : Q ⟨regs, heap', st'⟩) :
    WP (.op (.write v i r)) Q R ⟨regs, heap, st⟩ := by
  subst hy hh hst
  intro s hs
  have hx' : ((x : Int) = 0 ∨ x = 1) := by omega
  have hx1 : ((x : Int) = 1) = (x = 1) := by
    apply propext; omega
  have hr : (Lang.Op.write v i r).instr = .write v i r := rfl
  have key : exec (Lang.Op.write v i r).instr s =
      { s.next 1 with heap := s.heap.set id (cs.set k (decide (x = 1))) } := by
    simp only [hr, exec, State.cells?, hs.3, hs.2 v _ h0, hs.2 i _ h2, hs.2 r _ h3, h1,
      Option.map_some]
    simp only [hx1]
    rw [ite_eq_left ⟨by omega, by simpa using hk, hx'⟩]
    simp
  refine ⟨_, false, _, BigK.op _ s (by rw [key]; exact hs.1), ?_, by simpa using h⟩
  rw [key]
  exact ⟨hs.1, hs.2, by simp [hs.3], by have := hs.4; simp only [State.next] at this ⊢; omega⟩

theorem decide_bit (cs : List Bool) (i : Nat) : decide (bit cs i = 1) = cs.getD i false := by
  unfold bit; cases cs.getD i false <;> simp

/-- Writing a bit that was read from a vector. -/
theorem WP.write_bit {v i r id k j : Nat} {cs ds : List Bool} (h0 : regs[v]? = some (.vec id))
    (h1 : heap[id]? = some cs) (h2 : regs[i]? = some (N k)) (h3 : regs[r]? = some (N (bit ds j)))
    (hk : k < cs.length)
    (hh : heap.set id (cs.set k (ds.getD j false)) = heap') (hst : st + 1 = st')
    (h : Q ⟨regs, heap', st'⟩) :
    WP (.op (.write v i r)) Q R ⟨regs, heap, st⟩ :=
  WP.write h0 h1 h2 h3 hk (bit_le _ _) (decide_bit _ _) hh hst h

theorem WP.len {d v id n : Nat} {cs : List Bool} (h0 : regs[v]? = some (.vec id))
    (h1 : heap[id]? = some cs) (hn : cs.length = n)
    (hr : regs.set d (N n) = regs') (hst : st + 1 = st')
    (h : Q ⟨regs', heap, st'⟩) : WP (.op (.len d v)) Q R ⟨regs, heap, st⟩ := by
  subst hn
  refine WP.op_put (fun s hs => ?_) hr hst h
  have hh : s.heap[id]? = some cs := by rw [hs.3]; exact h1
  simp [exec, State.cells?, State.next, hs.1, hs.3, hs.2 v _ h0, h1]

theorem WP.toNum {d v id : Nat} {cs : List Bool} (h0 : regs[v]? = some (.vec id))
    (h1 : heap[id]? = some cs) (hr : regs.set d (N (ofBits cs)) = regs')
    (hst : st + (1 + 2 * cs.length) = st')
    (h : Q ⟨regs', heap, st'⟩) : WP (.op (.toNum d v)) Q R ⟨regs, heap, st⟩ := by
  refine WP.op_put (fun s hs => ?_) hr hst h
  have hh : s.heap[id]? = some cs := by rw [hs.3]; exact h1
  simp [exec, State.cells?, State.next, hs.1, hs.3, hs.2 v _ h0, h1]

theorem WP.toBits {d r k id : Nat} (h0 : regs[r]? = some (N k)) (hid : heap.length = id)
    (hh : heap ++ [BetterBound.toBits k] = heap')
    (hr : regs.set d (.vec id) = regs') (hst : st + (1 + 2 * (BetterBound.toBits k).length) = st')
    (h : Q ⟨regs', heap', st'⟩) : WP (.op (.toBits d r)) Q R ⟨regs, heap, st⟩ := by
  subst hid hh
  exact WP.op_put (fun s hs => by simp [exec, State.next, hs.1, hs.3, hs.2 r _ h0]) hr hst h

end Rules

/-! ## Whole programs -/

/-- What is known at the start of a run: the input is in register 0, and the
other registers up to `n` hold 0. -/
def start (n : Nat) (v : Val) (heap : List (List Bool)) : Env :=
  ⟨v :: List.replicate n (N 0), heap, 0⟩

theorem start_regs (n : Nat) (v : Val) (heap : List (List Bool)) : ∀ (r : Nat) (w : Val),
    (start n v heap).regs[r]? = some w → (if r = 0 then v else .num 0) = w := by
  intro r w hw
  cases r with
  | zero => simpa [start] using hw
  | succ r =>
    simp only [start, List.getElem?_cons_succ, List.getElem?_replicate] at hw
    split at hw
    · simpa [N] using hw
    · cases hw

/-- If following the whole program from its start ends with the answer `C` wants
and at most `T` steps, counting the last one for `halt`, then the machine code
halts with that answer within `T` steps. -/
theorem runs {p : Scheme.Program} {n : Nat} {v : Val} {heap : List (List Bool)}
    {T : Nat} {C : State → Prop}
    (h : WP p.main (fun e => e.steps + 1 ≤ T ∧ ∀ t : State,
      (∀ r w, e.regs[r]? = some w → t.regs r = w) → t.heap = e.heap → C t) (fun _ => False)
      (start n v heap)) :
    ∃ f, (run p.code f (State.init (fun r => if r = 0 then v else .num 0) heap)).status = .halted ∧
      (run p.code f (State.init (fun r => if r = 0 then v else .num 0) heap)).steps ≤ T ∧
      C (run p.code f (State.init (fun r => if r = 0 then v else .num 0) heap)) := by
  obtain ⟨t, k, e, h1, h2, h3⟩ := h (State.init (fun r => if r = 0 then v else .num 0) heap)
    ⟨rfl, start_regs n v heap, rfl, Nat.le_refl _⟩
  match k, h1, h3 with
  | true, _, h3 => exact absurd h3 (by simp)
  | false, h1, h3 =>
    simp only [Bool.false_eq_true, ite_false] at h3
    obtain ⟨f, hf, hfs, hfr, hfh, -⟩ := Scheme.Program.run h1 rfl rfl
    refine ⟨f, hf, by have := h2.4; omega, h3.2 _ (by rw [hfr]; exact h2.2) (by rw [hfh]; exact h2.3)⟩

/-- A flag, a register that holds 1 when `q` holds and 0 when it does not, is a
correct answer to the question `q`. -/
theorem flag_answers {q : Prop} {k : Nat} {s : State} (h1 : k ≤ 1) (h : k = 1 ↔ q)
    (h0 : s.regs 0 = N k) : (q ∧ s.regs 0 = .num 1) ∨ (¬ q ∧ s.regs 0 = .num 0) := by
  by_cases hk : k = 1
  · exact Or.inl ⟨h.mp hk, by rw [h0, hk]; rfl⟩
  · exact Or.inr ⟨fun hq => hk (h.mpr hq), by rw [h0, show k = 0 by omega]; rfl⟩

end BetterBound.Exec
