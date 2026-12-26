import BetterBound.Machines.Layout
import BetterBound.Machines.WordTools
/-!
# The operations as commands do what they should

Each operation takes at most 40 instructions for each step that it costs, for each of its arguments,
and once more.
-/
namespace BetterBound.Machines

/-- Follow the commands that have no loops. -/
macro "cmds" : tactic => `(tactic| (
  refine Run.mono (t := ?_) ?_ ?_ (fun _ h => h)
  rotate_left
  · (repeat' first
      | apply Run.seq
      | apply Run.const
      | apply Run.add
      | apply Run.sub
      | apply Run.load
      | apply Run.store
      | apply Run.ifLess
      | apply Run.skip)))

/-- What registers hold after some writes. -/
macro "regs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (discharger := omega) only [write_same, write_other, $ts,*])

section
variable {lo B K r : Nat} {A : List Nat} {H H' : Heap} {s : Store}

theorem Ends.le {v w w' s'} (h : Ends lo K r A s v H w s') (hw : w ≤ w') : Ends lo K r A s v H w' s' := by
  obtain ⟨A', h1, h2, h3, h4, h5⟩ := h; exact ⟨A', h1, h2, h3, by omega, h5⟩

/-- A value that is no vector is put into register `r`. -/
theorem ends_reg {v : Val} {w : Nat} {s' : Store} (hrep : Rep lo K A H s.mem (s.reg 3))
    (hm : s'.mem = s.mem) (ht : s'.reg 3 = s.reg 3) (hv : Enc K A v (s'.reg r)) (hs : Same r s s') :
    Ends lo K r A s v H w s' :=
  ⟨A, List.prefix_rfl, by rw [hm, ht]; exact hrep, hv, by omega, hs⟩

theorem add_ok {a b : Int} (hr : Ready K r s) (hrep : Rep lo K A H s.mem (s.reg 3))
    (ha : Enc K A (.int a) (s.reg r)) (hb : Enc K A (.int b) (s.reg (r + 1)))
    (hf : Fits K (.int (a + b))) (hB : 4 * K ≤ B) :
    Run lo B (opCmd r .add 2) s 2 (Ends lo K r A s (.int (a + b)) H 1) := by
  have h4 := hr.shift; have h5 := hr.high
  simp only [Enc] at ha hb
  simp only [Fits] at hf
  refine .seq (.add (by omega) (by omega) (.sub (by omega) ?_ ?_))
  · regs [h4]; omega
  · refine ends_reg hrep rfl (by regs [ne_eq]) ?_ fun i h1 h2 => by regs [ne_eq]
    regs [h4, Enc]; omega

theorem sub_ok {a b : Int} (hr : Ready K r s) (hrep : Rep lo K A H s.mem (s.reg 3))
    (ha : Enc K A (.int a) (s.reg r)) (hb : Enc K A (.int b) (s.reg (r + 1)))
    (hf : Fits K (.int (a - b))) (hB : 4 * K ≤ B) :
    Run lo B (opCmd r .sub 2) s 2 (Ends lo K r A s (.int (a - b)) H 1) := by
  have h4 := hr.shift; have h5 := hr.high
  simp only [Enc] at ha hb
  simp only [Fits] at hf
  refine .seq (.add (by omega) (by omega) (.sub (by omega) ?_ ?_))
  · regs [h4]; omega
  · refine ends_reg hrep rfl (by regs [ne_eq]) ?_ fun i h1 h2 => by regs [ne_eq]
    regs [h4, Enc]; omega

theorem const_ok {b : Bool} (hr : Ready K r s) (hrep : Rep lo K A H s.mem (s.reg 3)) (hB : 1 ≤ B) :
    Run lo B (.const r b.toNat) s 1 (Ends lo K r A s (.bool b) H 1) := by
  have h5 := hr.high
  refine .const (by omega) (by cases b <;> simp; omega) (ends_reg hrep rfl (by regs [ne_eq]) ?_
    fun i h1 h2 => by regs [ne_eq])
  regs [Enc]

theorem lt_ok {a b : Int} (hr : Ready K r s) (hrep : Rep lo K A H s.mem (s.reg 3))
    (ha : Enc K A (.int a) (s.reg r)) (hb : Enc K A (.int b) (s.reg (r + 1))) (hB : 4 * K ≤ B) :
    Run lo B (opCmd r .lt 2) s 2 (Ends lo K r A s (.bool (a < b)) H 1) := by
  simp only [Enc] at ha hb
  refine .ifLess (fun h => ?_) (fun h => ?_)
  · rw [decide_eq_true (show a < b by omega)]; exact const_ok (b := true) hr hrep (by omega)
  · rw [decide_eq_false (show ¬ a < b by omega)]; exact const_ok (b := false) hr hrep (by omega)

theorem eq_ok {a b : Int} (hr : Ready K r s) (hrep : Rep lo K A H s.mem (s.reg 3))
    (ha : Enc K A (.int a) (s.reg r)) (hb : Enc K A (.int b) (s.reg (r + 1))) (hB : 4 * K ≤ B) :
    Run lo B (opCmd r .eq 2) s 3 (Ends lo K r A s (.bool (a = b)) H 1) := by
  simp only [Enc] at ha hb
  refine .ifLess (fun h => ?_) (fun h => .ifLess (fun h' => ?_) (fun h' => ?_))
  · rw [decide_eq_false (show ¬ a = b by omega)]
    exact (const_ok (b := false) hr hrep (by omega)).mono (by omega) (fun _ h => h)
  · rw [decide_eq_false (show ¬ a = b by omega)]; exact const_ok (b := false) hr hrep (by omega)
  · rw [decide_eq_true (show a = b by omega)]; exact const_ok (b := true) hr hrep (by omega)

theorem length_ok {id : Nat} {cells : List Val} (hr : Ready K r s) (hrep : Rep lo K A H s.mem (s.reg 3))
    (ha : Enc K A (.vec id) (s.reg r)) (hc : H[id]? = some cells)
    (hf : Fits K (.int cells.length)) (hB : 4 * K ≤ B) :
    Run lo B (opCmd r .vectorLength 1) s 2 (Ends lo K r A s (.int cells.length) H 1) := by
  have h4 := hr.shift; have h5 := hr.high
  simp only [Enc] at ha
  simp only [Fits] at hf
  obtain ⟨b1, b2, b3, b4⟩ := hrep.block ha hc
  refine .seq (.load (by omega) b1 (.add (by omega) ?_ ?_))
  · regs [h4, b3]; omega
  · refine ends_reg hrep rfl (by regs [ne_eq]) ?_ fun i h1 h2 => by regs [ne_eq]
    regs [h4, b3, Enc]; omega

theorem ref_ok {id : Nat} {i : Int} {cells : List Val} {v : Val} (hr : Ready K r s)
    (hrep : Rep lo K A H s.mem (s.reg 3))
    (ha : Enc K A (.vec id) (s.reg r)) (hi : Enc K A (.int i) (s.reg (r + 1))) (hc : H[id]? = some cells)
    (h0 : 0 ≤ i) (hv : cells[i.toNat]? = some v) (hB : s.reg 3 + 4 * K ≤ B) :
    Run lo B (opCmd r .vectorRef 2) s 4 (Ends lo K r A s v H 1) := by
  have h4 := hr.shift; have h5 := hr.high; have h1 := hr.one
  simp only [Enc] at ha hi
  obtain ⟨b1, b2, b3, b4⟩ := hrep.block ha hc
  have hl := (List.getElem?_eq_some_iff.mp hv).1
  have e : s.reg r + (s.reg (r + 1) - K) + 1 = s.reg r + 1 + i.toNat := by omega
  refine .seq (.sub (by omega) (by omega) (.seq (.add (by omega) ?_ (.seq (.add (by omega) ?_
    (.load (by omega) ?_ ?_))))))
  · regs [h4]; omega
  · regs [h4, h1]; omega
  · regs [h4, h1]; omega
  · refine ends_reg hrep rfl (by regs [ne_eq]) ?_ fun i h1 h2 => by regs [ne_eq]
    regs [h4, h1, e]; exact b4 _ _ hv

theorem set_ok {id : Nat} {i : Int} {cells : List Val} {v : Val} (hr : Ready K r s)
    (hrep : Rep lo K A H s.mem (s.reg 3))
    (ha : Enc K A (.vec id) (s.reg r)) (hi : Enc K A (.int i) (s.reg (r + 1)))
    (hv : Enc K A v (s.reg (r + 2))) (hc : H[id]? = some cells)
    (h0 : 0 ≤ i) (hl : i.toNat < cells.length) (hB : s.reg 3 + 4 * K ≤ B) :
    Run lo B (opCmd r .vectorSet 3) s 5
      (Ends lo K r A s (.bool false) (H.set id (cells.set i.toNat v)) 1) := by
  have h4 := hr.shift; have h5 := hr.high; have h1 := hr.one
  simp only [Enc] at ha hi
  obtain ⟨b1, b2, b3, b4⟩ := hrep.block ha hc
  have e : s.reg r + (s.reg (r + 1) - K) + 1 = s.reg r + 1 + i.toNat := by omega
  refine .seq (.sub (by omega) (by omega) (.seq (.add (by omega) ?_ (.seq (.add (by omega) ?_
    (.seq (.store ?_ (.const (by omega) (by omega) ?_))))))))
  · regs [h4]; omega
  · regs [h4, h1]; omega
  · regs [h4, h1]; omega
  · refine ⟨A, List.prefix_rfl, ?_, ?_, ?_, fun i h1 h2 => by regs [ne_eq]⟩
    · regs [h4, h1, e]; exact hrep.set ha hc hl hv
    · regs [Enc]; rfl
    · regs [ne_eq]; omega

/-- A new vector: its cells stand behind `top`, and its address comes to register `r`. -/
theorem ends_new {cells : List Val} {w : Nat} {s' : Store} (hrep : Rep lo K A H s.mem (s.reg 3))
    (same : ∀ a, a < s.reg 3 → s'.mem a = s.mem a) (hl : s'.mem (s.reg 3) = cells.length)
    (hc : ∀ i v, cells[i]? = some v → Enc K A v (s'.mem (s.reg 3 + 1 + i)))
    (h3 : s'.reg 3 = s.reg 3 + cells.length + 1) (hv : s'.reg r = s.reg 3) (hw : cells.length + 1 ≤ w)
    (hs : Same r s s') : Ends lo K r A s (.vec H.length) (H ++ [cells]) w s' := by
  refine ⟨A ++ [s.reg 3], List.prefix_append _ _, ?_, ?_, by omega, hs⟩
  · rw [h3]; exact hrep.new same hl hc
  · simp only [Enc, hv, ← hrep.size]; simp

theorem make_ok {n : Int} {v : Val} (hr : Ready K r s) (hrep : Rep lo K A H s.mem (s.reg 3))
    (hn : Enc K A (.int n) (s.reg r)) (hv : Enc K A v (s.reg (r + 1))) (h0 : 0 ≤ n)
    (hB : s.reg 3 + n.toNat + 1 + 4 * K ≤ B) :
    Run lo B (opCmd r .makeVector 2) s (3 * n.toNat + 7)
      (Ends lo K r A s (.vec H.length) (H ++ [List.replicate n.toNat v]) (n.toNat + 1)) := by
  have h4 := hr.shift; have h5 := hr.high; have h1 := hr.one; have hz := hr.zero
  have hlo := hrep.low
  simp only [Enc] at hn
  have e : s.reg r - K = n.toNat := by omega
  refine Run.mono (t := 1 + (1 + (1 + (1 + (1 + (n.toNat * (2 + 1) + 1 + 1)))))) (.seq (.sub (by omega)
    (by omega) (.seq (.store ?_ (.seq (.add (by omega) ?_ (.seq (.add (by omega) ?_ (.seq (.add (by omega) ?_
    (.seq (Run.while (fun m s' => s'.reg 3 + m = s.reg 3 + 1 + n.toNat ∧
      s.reg 3 + 1 ≤ s'.reg 3 ∧
      s'.reg (r + 3) = s.reg 3 + 1 + n.toNat ∧ s'.reg (r + 2) = s.reg 3 ∧ s'.reg (r + 1) = s.reg (r + 1) ∧
      Same r s s' ∧ (∀ a, a < s.reg 3 → s'.mem a = s.mem a) ∧ s'.mem (s.reg 3) = n.toNat ∧
      ∀ a, s.reg 3 + 1 ≤ a → a < s'.reg 3 → s'.mem a = s.reg (r + 1)) ?_ ?_ _ _ ?_))))))))))))
    (by omega) (fun _ h => h)
  · regs [ne_eq]; exact hlo
  · regs [hz]; omega
  · regs [h1]; omega
  · regs [h1, h4]; omega
  · rintro s' ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have hz' : s'.reg 0 = 0 := (i6 0 (by omega) (by omega)).trans hz
    refine ⟨by omega, .add (by omega) (by omega) (ends_new hrep i7 (by simp [i8]) ?_ ?_ ?_ (by simp) ?_)⟩
    · intro i w hw
      obtain ⟨h6, h7⟩ := List.getElem?_eq_some_iff.mp hw
      simp only [List.length_replicate] at h6
      rw [i9 _ (by omega) (by omega)]
      rw [← h7, List.getElem_replicate]; exact hv
    · regs [List.length_replicate]; omega
    · regs [i4, hz']; rfl
    · intro i h6 h7; regs [ne_eq]; exact i6 i h6 h7
  · rintro m s' ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have h1' : s'.reg 1 = 1 := (i6 1 (by omega) (by omega)).trans h1
    refine ⟨by omega, .seq (.store (by omega) (.add (by omega) (by simp only; omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))⟩
    · regs [h1']; omega
    · regs [h1']; omega
    · regs [ne_eq]; exact i3
    · regs [ne_eq]; exact i4
    · regs [ne_eq]; exact i5
    · intro i h6 h7; regs [ne_eq]; exact i6 i h6 h7
    · intro a ha; regs [ne_eq]; exact i7 a ha
    · regs [ne_eq]; exact i8
    · intro a ha hb
      simp only [write_same, h1'] at hb
      by_cases h : a = s'.reg 3
      · subst h; regs [i5]
      · regs [ne_eq]; exact i9 a ha (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · regs [h1]
    · regs [h1]; exact Nat.le_refl _
    · regs [h1, h4, e]
    · regs [hz]; rfl
    · regs [ne_eq]
    · intro i h6 h7; regs [ne_eq]
    · intro a ha; regs [ne_eq]
    · regs [h4, e]
    · intro a ha hb; simp (discharger := omega) only [write_same, write_other, h1] at hb; omega

theorem putCells_ok : ∀ (n r : Nat) (s : Store), s.reg 1 = 1 → 5 ≤ r → lo ≤ s.reg 3 → s.reg 3 + n ≤ B →
    Run lo B (putCells r n) s (2 * n) fun s' => s'.reg 3 = s.reg 3 + n ∧ (∀ i, i ≠ 3 → s'.reg i = s.reg i) ∧
      (∀ a, a < s.reg 3 → s'.mem a = s.mem a) ∧ ∀ i, i < n → s'.mem (s.reg 3 + i) = s.reg (r + i)
  | 0, r, s, _, _, _, _ => .skip ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => by omega⟩
  | n + 1, r, s, h1, h5, hlo, hB => by
    refine Run.mono (t := 1 + (1 + 2 * n)) (.seq (.store hlo (.seq (.add (by omega) (by simp only; omega)
      ((putCells_ok n (r + 1) _ (by regs [h1]) (by omega) (by regs [h1]; omega) (by regs [h1]; omega)).mono
        (Nat.le_refl _) ?_))))) (by omega) (fun _ h => h)
    rintro s' ⟨i1, i2, i3, i4⟩
    simp only [write_same, h1] at i1 i3 i4
    refine ⟨by omega, fun i hi => ?_, fun a ha => ?_, fun i hi => ?_⟩
    · rw [i2 i hi]; regs [ne_eq]
    · rw [i3 a (by omega)]; regs [ne_eq]
    · obtain _ | i := i
      · rw [i3 _ (by omega)]; simp only [Nat.add_zero, write_same]
      · have := i4 i (by omega)
        rw [show s.reg 3 + (i + 1) = s.reg 3 + 1 + i by omega, this]
        regs [ne_eq]; rw [show r + 1 + i = r + (i + 1) by omega]

theorem vector_ok {vs : List Val} (hr : Ready K r s) (hrep : Rep lo K A H s.mem (s.reg 3))
    (hv : ∀ i v, vs[i]? = some v → Enc K A v (s.reg (r + i))) (hB : s.reg 3 + vs.length + 1 ≤ B) :
    Run lo B (opCmd r .vector vs.length) s (2 * vs.length + 5)
      (Ends lo K r A s (.vec H.length) (H ++ [vs]) (vs.length + 1)) := by
  have h5 := hr.high; have h1 := hr.one; have hz := hr.zero
  have hlo := hrep.low
  refine Run.mono (t := 1 + (1 + (1 + (1 + (2 * vs.length + 1))))) (.seq (.const (by omega) (by omega)
    (.seq (.store ?_ (.seq (.add (by omega) ?_ (.seq (.add (by omega) ?_ (.seq ((putCells_ok _ _ _ ?_ (by omega)
      ?_ ?_).mono (Nat.le_refl _) ?_)))))))))) (by omega) (fun _ h => h)
  · regs [ne_eq]; exact hlo
  · regs [hz]; omega
  · regs [h1]; omega
  · regs [h1]
  · regs [h1]; omega
  · regs [h1]; omega
  · rintro s' ⟨i1, i2, i3, i4⟩
    simp (discharger := omega) only [write_same, write_other, h1, hz, Nat.add_zero] at i1 i3 i4
    have e : s'.reg (r + vs.length) = s.reg 3 := by rw [i2 _ (by omega)]; regs [hz]; rfl
    have hz' : s'.reg 0 = 0 := by rw [i2 _ (by omega)]; regs [hz]
    refine .add (by omega) (by omega) (ends_new hrep ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _) ?_)
    · intro a ha; rw [i3 a (by omega)]; regs [ne_eq]
    · rw [i3 _ (by omega)]; regs [ne_eq]
    · intro i v h
      have hi := (List.getElem?_eq_some_iff.mp h).1
      have := i4 i hi
      dsimp only
      rw [this]; regs [ne_eq]; exact hv i v h
    · regs [ne_eq]; omega
    · regs [e, hz']; rfl
    · intro i h6 h7; regs [ne_eq]; rw [i2 i h7]; regs [ne_eq]

theorem bools_get : ∀ {cells : List Val} {bs : List Bool}, bools cells = some bs →
    cells = bs.map .bool
  | [], bs, h => by cases h; rfl
  | .bool b :: vs, bs, h => by
    simp only [bools, Option.map_eq_some_iff] at h
    obtain ⟨cs, h1, rfl⟩ := h
    rw [bools_get h1]; rfl
  | .int _ :: _, _, h | .vec _ :: _, _, h => by simp [bools] at h

theorem ofBits_drop_step {bs : List Bool} {m : Nat} (h : m < bs.length) :
    ofBits (bs.drop m) = bs[m].toNat + 2 * ofBits (bs.drop (m + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem ofBits_drop_le (bs : List Bool) (m : Nat) : ofBits (bs.drop m) ≤ ofBits bs := by
  rw [ofBits_drop, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _

theorem toNumber_ok {id : Nat} {cells : List Val} {bs : List Bool} (hr : Ready K r s)
    (hrep : Rep lo K A H s.mem (s.reg 3)) (ha : Enc K A (.vec id) (s.reg r)) (hc : H[id]? = some cells)
    (hb : bools cells = some bs) (hf : Fits K (.int (ofBits bs))) (hB : s.reg 3 + 4 * K ≤ B) :
    Run lo B (opCmd r .toNumber 1) s (5 * bs.length + 5) (Ends lo K r A s (.int (ofBits bs)) H 1) := by
  have h4 := hr.shift; have h5 := hr.high; have h1 := hr.one; have hz := hr.zero
  cases bools_get hb
  simp only [Enc] at ha
  simp only [Fits] at hf
  obtain ⟨b1, b2, b3, b4⟩ := hrep.block ha hc
  rw [List.length_map] at b2 b3
  refine Run.mono (t := 1 + (1 + (1 + (bs.length * (1 + (1 + (1 + 1)) + 1) + 1 + 1)))) (.seq (.const (by omega)
    (by omega) (.seq (.load (by omega) ?_ (.seq (.add (by omega) ?_
    (.seq (Run.while (fun m s' => m ≤ bs.length ∧ s'.reg r = s.reg r ∧ s'.reg (r + 2) = s.reg r + m ∧
      s'.reg (r + 1) = ofBits (bs.drop m) ∧ Same r s s' ∧ s'.reg 3 = s.reg 3 ∧ s'.mem = s.mem)
      ?_ ?_ _ _ ?_)))))))) (by omega) (fun _ h => h)
  · regs [ne_eq]; exact b1
  · regs [b3]; omega
  · rintro s' ⟨-, i1, i2, i3, i4, i5, i6⟩
    simp only [List.drop_zero] at i3
    have h4' : s'.reg 4 = K := (i4 4 (by omega) (by omega)).trans h4
    refine ⟨by omega, .add (by omega) (by omega) (ends_reg hrep i6 ?_ ?_ ?_)⟩
    · regs [ne_eq]; exact i5
    · regs [i3, h4', Enc]; omega
    · intro i h6 h7; regs [ne_eq]; exact i4 i h6 h7
  · rintro m s' ⟨i0, i1, i2, i3, i4, i5, i6⟩
    have h1' : s'.reg 1 = 1 := (i4 1 (by omega) (by omega)).trans h1
    have hm := b4 m (.bool bs[m]) (by simp)
    simp only [Enc] at hm
    have h7 := ofBits_drop_step i0
    have h8 := ofBits_drop_le bs m
    have h9 : s'.mem (s'.reg (r + 2)) = bs[m].toNat := by
      rw [i6, i2, ← hm, Nat.add_right_comm]; rfl
    refine ⟨by omega, .seq (.add (by omega) (by omega) (.seq (.load (by omega) ?_ (.seq (.add (by omega) ?_
      (.sub (by omega) ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))⟩
    · regs [ne_eq]; omega
    · regs [h9]; omega
    · regs [h1']; omega
    · omega
    · regs [ne_eq]; exact i1
    · regs [h1']; omega
    · regs [h9]; omega
    · intro i h6 h7; regs [ne_eq]; exact i4 i h6 h7
    · regs [ne_eq]; exact i5
    · exact i6
  · refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · regs [ne_eq]
    · regs [b3]; omega
    · regs [ne_eq]; simp [ofBits]
    · intro i h6 h7; regs [ne_eq]
    · regs [ne_eq]

theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih =>
    simp only [ofBits, List.length_cons, Nat.pow_succ]; have := Bool.toNat_le b; omega

theorem ofBits_take_step {bs : List Bool} {m : Nat} (h : m < bs.length) :
    ofBits (bs.take (m + 1)) = ofBits (bs.take m) + 2 ^ m * bs[m].toNat := by
  rw [List.take_succ_eq_append_getElem h, ofBits_append, List.length_take, Nat.min_eq_left (by omega)]
  simp [ofBits]

theorem pow_le_iff (n j : Nat) : 2 ^ j ≤ n ↔ j < (toBits n).length := by
  rw [length_toBits]
  split
  · next h => subst h; have := Nat.two_pow_pos j; omega
  · next h => rw [← Nat.le_log2 h]; omega

theorem toVector_ok {n : Int} (hr : Ready K r s) (hrep : Rep lo K A H s.mem (s.reg 3))
    (hn : Enc K A (.int n) (s.reg r)) (h0 : 0 ≤ n)
    (hB : s.reg 3 + (toBits n.toNat).length + 1 + 4 * K ≤ B) :
    Run lo B (opCmd r .toVector 1) s (10 * (toBits n.toNat).length + 12)
      (Ends lo K r A s (.vec H.length) (H ++ [(toBits n.toNat).map .bool]) ((toBits n.toNat).length + 1)) := by
  have h4 := hr.shift; have h5 := hr.high; have h1 := hr.one; have hz := hr.zero
  have hlo := hrep.low
  simp only [Enc] at hn
  have hp := pow_le_iff n.toNat
  have hof := ofBits_toBits n.toNat
  generalize toBits n.toNat = bs at *
  generalize hN : n.toNat = N at *
  have e : s.reg r - K = N := by omega
  let T := s.reg 3
  have hT : s.reg 3 = T := rfl
  refine Run.mono (t := 1 + (1 + (1 + (1 + (bs.length * (1 + (1 + 1) + 1) + 1 + (1 + (1 + (1 + (1 +
      (bs.length * (1 + (1 + (2 + 1)) + 1) + 1 + (1 + 1))))))))))) (.seq (.sub (by omega) (by omega)
    (.seq (.add (by omega) ?_ (.seq (.const (by omega) (by omega) (.seq (.add (by omega) ?_
    (.seq (Run.while (fun m s' => m ≤ bs.length ∧ s'.reg r = N ∧ s'.reg (r + 1) = N + 1 ∧
        s'.reg (r + 2) = 2 ^ (bs.length - m) ∧ s'.reg (r + 3) = T + 1 + (bs.length - m) ∧ Same r s s' ∧
        s'.reg 3 = T ∧ (∀ a, a < T → s'.mem a = s.mem a) ∧
        ∀ i, i < bs.length - m → s'.mem (T + 1 + i) = 2 ^ i)
      ?_ ?_ _ _ ?_)))))))))) (by omega) (fun _ h => h)
  · regs [h4, h1]; omega
  · regs [h1]; omega
  · rintro s' ⟨-, i1, i2, i3, i4, i5, i6, i7, i8⟩
    simp only [Nat.sub_zero] at i3 i4 i8
    have h1' : s'.reg 1 = 1 := (i5 1 (by omega) (by omega)).trans h1
    have hz' : s'.reg 0 = 0 := (i5 0 (by omega) (by omega)).trans hz
    have := hp bs.length
    refine ⟨by omega, .seq (.add (by omega) (by omega) (.seq (.add (by omega) ?_ (.seq (.sub (by omega) ?_
      (.seq (.store ?_ (.seq (Run.while (fun m t => m ≤ bs.length ∧ t.reg r = ofBits (bs.take m) ∧
        t.reg (r + 1) = T + 1 ∧ t.reg (r + 3) = T + 1 + m ∧ t.reg (r + 4) = T + 1 + bs.length ∧ Same r s t ∧
        t.reg 3 = T ∧ (∀ a, a < T → t.mem a = s.mem a) ∧ t.mem T = bs.length ∧
        (∀ i, i < m → t.mem (T + 1 + i) = 2 ^ i) ∧
        ∀ i (h : i < bs.length), m ≤ i → t.mem (T + 1 + i) = bs[i].toNat)
      ?_ ?_ _ _ ?_)))))))))⟩
    · regs [h1']; omega
    · regs [h1', i6]; omega
    · regs [i6]; exact hlo
    · rintro t ⟨-, j1, j2, j3, j4, j5, j6, j7, j8, -, j9⟩
      have hz'' : t.reg 0 = 0 := (j5 0 (by omega) (by omega)).trans hz
      refine ⟨by omega, .seq (.add (by omega) (by omega) (.add (by omega) ?_
        (ends_new hrep ?_ ?_ ?_ ?_ ?_ ?_ ?_)))⟩
      · regs [hz'']; omega
      · exact j7
      · simpa using j8
      · intro i v hv
        obtain ⟨h6, h7⟩ := List.getElem?_eq_some_iff.mp hv
        simp only [List.length_map] at h6
        simp only [List.getElem_map] at h7
        subst h7
        exact j9 i h6 (Nat.zero_le _)
      · regs [hz'', List.length_map]; omega
      · regs [hz'']; omega
      · simp
      · intro i h6 h7; regs [ne_eq]; exact j5 i h6 h7
    · rintro m t ⟨j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10⟩
      have h1'' : t.reg 1 = 1 := (j5 1 (by omega) (by omega)).trans h1
      have hz'' : t.reg 0 = 0 := (j5 0 (by omega) (by omega)).trans hz
      have k1 := ofBits_take_step j0
      have k2 := ofBits_lt (bs.take m)
      rw [List.length_take, Nat.min_eq_left (by omega)] at k2
      have k3 : t.mem (T + 1 + m) = 2 ^ m := j9 m (by omega)
      have k4 : t.reg (r + 3) - t.reg 1 = T + 1 + m := by omega
      refine ⟨by omega, .seq (.sub (by omega) (by omega) (.seq (.load (by omega) ?_ (.ifLess (t := 2) (fun h => ?_)
        (fun h => ?_)))))⟩
      · regs [k4]; omega
      · simp (discharger := omega) only [write_same, write_other, k4, k3, j1] at h
        have hb : bs[m] = false := by
          cases hb : bs[m] with
          | false => rfl
          | true => rw [hb] at k1; simp only [Bool.toNat_true] at k1; omega
        rw [hb] at k1
        simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at k1
        refine Run.mono (t := 1) (.store ?_ ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) (by omega)
          (fun _ h => h)
        · regs [k4]; omega
        · regs [ne_eq]; omega
        · regs [ne_eq]; exact j2
        · regs [ne_eq]; exact k4
        · regs [ne_eq]; exact j4
        · intro i h6 h7; regs [ne_eq]; exact j5 i h6 h7
        · regs [ne_eq]; exact j6
        · intro a ha; regs [k4]; exact j7 a ha
        · regs [k4]; exact j8
        · intro i hi; regs [k4]; exact j9 i (by omega)
        · intro i h h'
          by_cases hi : i = m
          · subst hi; regs [k4]; rw [hz'', hb]; rfl
          · regs [k4]; exact j10 i h (by omega)
      · simp (discharger := omega) only [write_same, write_other, k4, k3, j1] at h
        have hb : bs[m] = true := by
          cases hb : bs[m] with
          | true => rfl
          | false =>
            rw [hb] at k1; simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at k1; omega
        rw [hb] at k1
        simp only [Bool.toNat_true, Nat.mul_one] at k1
        refine .seq (.sub (by omega) ?_ (.store ?_ ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
        · regs [k4, k3]; omega
        · regs [k4]; omega
        · regs [k4, k3]; omega
        · regs [ne_eq]; exact j2
        · regs [ne_eq]; exact k4
        · regs [ne_eq]; exact j4
        · intro i h6 h7; regs [ne_eq]; exact j5 i h6 h7
        · regs [ne_eq]; exact j6
        · intro a ha; regs [k4]; exact j7 a ha
        · regs [k4]; exact j8
        · intro i hi; regs [k4]; exact j9 i (by omega)
        · intro i h h'
          by_cases hi : i = m
          · subst hi; regs [k4]; rw [h1'', hb]; rfl
          · regs [k4]; exact j10 i h (by omega)
    · refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · regs [ne_eq]; rw [List.take_length]; omega
      · regs [h1', i6]
      · regs [ne_eq]; exact i4
      · regs [hz']; omega
      · intro i h6 h7; regs [ne_eq]; exact i5 i h6 h7
      · regs [ne_eq]; exact i6
      · intro a ha; regs [i6]; exact i7 a ha
      · regs [i6, h1', i4]; omega
      · intro i hi; regs [i6]; exact i8 i hi
      · intro i h h'; omega
  · rintro m s' ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8⟩
    have h1' : s'.reg 1 = 1 := (i5 1 (by omega) (by omega)).trans h1
    have k1 := (hp (bs.length - (m + 1))).mpr (by omega)
    have k2 : bs.length - m = bs.length - (m + 1) + 1 := by omega
    refine ⟨by omega, .seq (.store (by omega) (.seq (.add (by omega) (by simp only; omega) (.add (by omega) ?_
      ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))⟩
    · regs [h1']; omega
    · regs [ne_eq]; exact i1
    · regs [ne_eq]; exact i2
    · regs [i3]; rw [k2, Nat.pow_succ]; omega
    · regs [h1']; omega
    · intro i h6 h7; regs [ne_eq]; exact i5 i h6 h7
    · regs [ne_eq]; exact i6
    · intro a ha; regs [ne_eq]; exact i7 a ha
    · intro i hi
      by_cases h : i = bs.length - (m + 1)
      · subst h; rw [← i4]; regs [i3]
      · regs [i4]; exact i8 i (by omega)
  · refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · regs [h4, e]
    · regs [h4, e, h1]
    · regs [ne_eq]; simp
    · regs [h1]; omega
    · intro i h6 h7; regs [ne_eq]
    · regs [hT]
    · intro a ha; rfl
    · intro i hi; omega

/-- **Each operation as a command.** -/
theorem op_ok {o : Op} {vs : List Val} {v : Val} {k : Nat} (h : o.run vs ⟨H, 0⟩ = some (v, ⟨H', k⟩))
    (hf : Fits K v) (hr : Ready K r s) (hrep : Rep lo K A H s.mem (s.reg 3))
    (ha : ∀ i v, vs[i]? = some v → Enc K A v (s.reg (r + i))) (hB : s.reg 3 + k + 1 + 4 * K ≤ B) :
    Run lo B (opCmd r o vs.length) s (12 * (k + 1)) (Ends lo K r A s v H' (k + 1)) := by
  have l : ∀ {xs : List Val} {x : Val} {i : Nat}, vs = xs → xs[i]? = some x → Enc K A x (s.reg (r + i)) :=
    fun e hx => ha _ _ (e ▸ hx)
  unfold Op.run at h
  split at h <;>
    (try simp only [State.new, State.pay, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, State.mk.injEq, Nat.zero_add] at h)
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact (add_ok hr hrep (l rfl (i := 0) rfl) (l rfl (i := 1) rfl) hf (by omega)).mono (by omega)
      fun _ h => h.le (by omega)
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact (sub_ok hr hrep (l rfl (i := 0) rfl) (l rfl (i := 1) rfl) hf (by omega)).mono (by omega)
      fun _ h => h.le (by omega)
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact (eq_ok hr hrep (l rfl (i := 0) rfl) (l rfl (i := 1) rfl) (by omega)).mono (by omega)
      fun _ h => h.le (by omega)
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact (lt_ok hr hrep (l rfl (i := 0) rfl) (l rfl (i := 1) rfl) (by omega)).mono (by omega)
      fun _ h => h.le (by omega)
  · obtain ⟨h0, rfl, rfl, rfl⟩ := h
    simp only [List.length_replicate] at hB ⊢
    exact (make_ok hr hrep (l rfl (i := 0) rfl) (l rfl (i := 1) rfl) h0 (by omega)).mono (by omega)
      fun _ h => h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact (vector_ok hr hrep ha (by omega)).mono (by omega) fun _ h => h
  · obtain ⟨cells, hc, h0, v, hv, rfl, rfl, rfl⟩ := h
    exact (ref_ok hr hrep (l rfl (i := 0) rfl) (l rfl (i := 1) rfl) hc h0 hv (by omega)).mono (by omega)
      fun _ h => h
  · obtain ⟨cells, hc, ⟨h0, hl⟩, rfl, rfl, rfl⟩ := h
    exact (set_ok hr hrep (l rfl (i := 0) rfl) (l rfl (i := 1) rfl) (l rfl (i := 2) rfl) hc h0 hl
      (by omega)).mono (by omega) fun _ h => h
  · obtain ⟨cells, hc, rfl, rfl, rfl⟩ := h
    exact (length_ok hr hrep (l rfl (i := 0) rfl) hc hf (by omega)).mono (by omega) fun _ h => h
  · obtain ⟨cells, hc, bs, hb, rfl, rfl, rfl⟩ := h
    exact (toNumber_ok hr hrep (l rfl (i := 0) rfl) hc hb hf (by omega)).mono (by omega)
      fun _ h => h.le (by omega)
  · obtain ⟨h0, rfl, rfl, rfl⟩ := h
    simp only [List.length_map] at hB ⊢
    exact (toVector_ok hr hrep (l rfl (i := 0) rfl) h0 (by omega)).mono (by omega) fun _ h => h
  · cases h

end
end BetterBound.Machines
