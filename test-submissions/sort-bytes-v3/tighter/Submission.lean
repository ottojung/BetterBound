import BetterBound.Problems.SortBytes

/-! A sharper proof for the reference program: counting the comparison loop's
steps more closely gives a bound of 153 n² + 100 n + 16 steps, so a score of at
most 575, below the starting record of 659. It reuses the reference program's
lemmas wherever their bounds are tight enough. -/

open BetterBound BetterBound.Lang BetterBound.Scheme BetterBound.Problems.SortBytes

set_option linter.unusedSimpArgs false
-- Every rewriting step names its rules (`simp only`), because Mathlib, which
-- this file imports through the problem, adds rules of its own that change how
-- the symbolic runs simplify.
set_option maxHeartbeats 4000000

/-- `big_auto_t` with a fixed list of rewriting rules, so that it works the same
with Mathlib's extra rules loaded. -/
macro "big_auto_t" : tactic => `(tactic| (repeat' first
  | exact Big.skip _
  | (apply Big.op; simp_all only [List.flatten_append, List.flatten_cons, pull_add, Nat.reduceLeDiff, Int.cast_ofNat_Int, exec, Op.instr, tick_regs, State.next, tick_heap, tick_steps, tick_status, pull_add_succ_sub_one, setReg, Nat.succ_ne_self, ↓reduceIte, State.cells?, reduceCtorEq, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, Nat.reduceEqDiff, Int.natCast_nonneg, Int.toNat_natCast, pull_ite, Val.num.injEq, pull_add_one])
  | apply Big.block_cons
  | apply Big.seq))

namespace BetterBoundSubmission

theorem cmp_loop_t {L I J K GO : Nat} {P R : List (List Bool)} {X Y : List Bool}
    (hP : Bytes P) (hX : X.length = 8) (hY : Y.length = 8) (hJ : J = 8 * P.length)
    (hK : K = J + 8) :
    ∀ b, b ≤ 8 → X.drop b = Y.drop b → ∀ s, Is L I J K GO 0 (P ++ X :: Y :: R).flatten s →
      s.regs 8 = .num (J + b) → s.regs 9 = .num (K + b) →
      ∃ t, Big (Stmt.loop (.ne 8 3) compareBit) s t ∧
        Is L I J K GO (if ofBits Y < ofBits X then 1 else 0) (P ++ X :: Y :: R).flatten t ∧
        t.steps ≤ s.steps + 7 * b + 4 := by
  intro b
  induction b with
  | zero =>
    intro _ hd s hs h8 _
    have hXY : X = Y := by simpa only [List.drop_zero] using hd
    subst hXY
    refine ⟨Lang.tick s 1, Big.loop_ne_done hs.status h8 hs.r3 (by omega), ?_, by simp only [tick_steps, Nat.mul_zero, Nat.add_zero, Nat.add_le_add_iff_right, Nat.le_add_right]⟩
    simpa only [Nat.lt_irrefl, ↓reduceIte, List.flatten_append, List.flatten_cons] using hs.tick 1
  | succ b ih =>
    intro hb hd s hs h8 h9
    have hbX : b < X.length := by omega
    have hbY : b < Y.length := by omega
    have hrx : (P ++ X :: Y :: R).flatten[J + b]? = some X[b] := by
      rw [hJ, getElem?_flatten_mid hP b hbX, List.getElem?_eq_getElem hbX]
    have hry : (P ++ X :: Y :: R).flatten[K + b]? = some Y[b] := by
      rw [hK, hJ, getElem?_flatten_next hP hX b hbY, List.getElem?_eq_getElem hbY]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9', h10, -, -, ⟨v10, h13⟩,
      ⟨v11, h14⟩, ⟨v12, h15⟩, h16⟩ := hs
    -- the four instructions before the test
    obtain ⟨u, hu, hu1, hu8, hu9, hu10, hu11, hus⟩ : ∃ u,
        Big (Stmt.block [.op (.dec 8), .op (.dec 9), .op (.read 10 0 8),
          .op (.read 11 0 9)]) (Lang.tick s 1) u ∧
        Is L I J K GO 0 (P ++ X :: Y :: R).flatten u ∧
        u.regs 8 = .num (J + b) ∧ u.regs 9 = .num (K + b) ∧
        u.regs 10 = .num (if X[b] then 1 else 0) ∧ u.regs 11 = .num (if Y[b] then 1 else 0) ∧
        u.steps = s.steps + 5 := by
      refine ⟨?t, ?big, ?is, ?r8, ?r9, ?r10, ?r11, ?st⟩
      case big => big_auto_t
      case is => constructor <;> simp_all only [List.flatten_append, List.flatten_cons, pull_add, Nat.reduceLeDiff, Int.cast_ofNat_Int, exec, Op.instr, State.cells?, tick, State.next, pull_add_succ_sub_one, setReg, Nat.succ_ne_self, ↓reduceIte, reduceCtorEq, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, Nat.reduceEqDiff, Int.natCast_nonneg, Int.toNat_natCast, pull_ite, Val.num.injEq, exists_eq']
      all_goals simp_all only [List.flatten_append, List.flatten_cons, pull_add, Nat.reduceLeDiff, Int.cast_ofNat_Int, exec, Op.instr, State.cells?, tick, State.next, pull_add_succ_sub_one, setReg, Nat.succ_ne_self, ↓reduceIte, reduceCtorEq, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, Nat.reduceEqDiff, Int.natCast_nonneg, Int.toNat_natCast, pull_ite, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff] <;> omega
    have hd' : X.drop (b + 1) = Y.drop (b + 1) := hd
    by_cases hxy : X[b] = Y[b]
    · -- equal bits: carry on one bit lower
      have hite : Big (Stmt.ite (.ne 10 11) (Stmt.block [.op (.copy 7 10), .op (.copy 8 3)])
          .skip) u (Lang.tick u 1) :=
        Big.ite_ne_false hu10 hu11 (by rw [hxy]) (Big.skip _)
      have hbody : Big compareBit (Lang.tick s 1) (Lang.tick u 1) :=
        Big.block_append hu (Big.block_cons hite (Big.skip _))
      have hdb : X.drop b = Y.drop b :=
        drop_eq_of_getElem? (by omega) hd' hbX
          (by rw [List.getElem?_eq_getElem hbX, List.getElem?_eq_getElem hbY, hxy])
      obtain ⟨t, ht, hti, hts⟩ := ih (by omega) hdb (Lang.tick (Lang.tick u 1) 1)
        ((hu1.tick 1).tick 1) (by simpa only [tick_regs, pull_add] using hu8) (by simpa only [tick_regs, pull_add] using hu9)
      refine ⟨t, Big.loop_ne_step h8 h6 (by omega) hbody ht, hti, ?_⟩
      simp only [tick_steps] at hts; omega
    · -- the first differing bit decides
      obtain ⟨r, hr, hr1, hr8, hrs⟩ : ∃ r,
          Big (Stmt.block [.op (.copy 7 10), .op (.copy 8 3)]) (Lang.tick u 1) r ∧
          Is L I J K GO (if X[b] then 1 else 0) (P ++ X :: Y :: R).flatten r ∧
          r.regs 8 = .num J ∧ r.steps = u.steps + 3 := by
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, -, ⟨w9, g12⟩, ⟨w10, g13⟩,
          ⟨w11, g14⟩, ⟨w12, g15⟩, g16⟩ := hu1
        refine ⟨?t2, ?big2, ?is2, ?r82, ?st2⟩
        case big2 => big_auto_t
        case is2 => constructor <;> simp_all only [List.flatten_append, List.flatten_cons, pull_add, Nat.reduceLeDiff, Int.cast_ofNat_Int, tick, Val.num.injEq, pull_ite, exec, Op.instr, State.next, setReg, Nat.reduceEqDiff, ↓reduceIte, reduceCtorEq, exists_eq', Nat.succ_ne_self]
        all_goals simp_all only [List.flatten_append, List.flatten_cons, pull_add, Nat.reduceLeDiff, Int.cast_ofNat_Int, tick, Val.num.injEq, pull_ite, exec, Op.instr, State.next, setReg, Nat.reduceEqDiff, ↓reduceIte, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff] <;> omega
      have hne : (if X[b] then (1 : Int) else 0) ≠ (if Y[b] then 1 else 0) := by
        cases hx : X[b] <;> cases hy : Y[b] <;> simp_all only [List.flatten_append, List.flatten_cons, pull_add, Nat.reduceLeDiff, Int.cast_ofNat_Int, Bool.false_eq_true, ↓reduceIte, not_true_eq_false, not_false_eq_true, ne_eq, Int.reduceEq, Bool.true_eq_false]
      have hite : Big (Stmt.ite (.ne 10 11) (Stmt.block [.op (.copy 7 10), .op (.copy 8 3)])
          .skip) u (Lang.tick r 1) := Big.ite_ne_true hu10 hu11 hne hr
      have hbody : Big compareBit (Lang.tick s 1) (Lang.tick r 1) :=
        Big.block_append hu (Big.block_cons hite (Big.skip _))
      have hdone : Big (Stmt.loop (.ne 8 3) compareBit) (Lang.tick (Lang.tick r 1) 1)
          (Lang.tick (Lang.tick (Lang.tick r 1) 1) 1) :=
        Big.loop_ne_done (by simpa only [tick_status] using hr1.status) (by simpa only [tick_regs] using hr8)
          (by simpa only [tick_regs] using hr1.r3) rfl
      refine ⟨_, Big.loop_ne_step h8 h6 (by omega) hbody hdone, ?_, ?_⟩
      · have hlt := lt_iff_of_top (by omega) hbX hd' (List.getElem?_eq_getElem hbX)
          (List.getElem?_eq_getElem hbY) hxy
        have hgt : (if X[b] then 1 else 0) = (if ofBits Y < ofBits X then 1 else 0) := by
          cases hx : X[b] <;> first | (simp_all only [List.flatten_append, List.flatten_cons, pull_add, Bool.false_eq_true, ↓reduceIte, Nat.reduceLeDiff, Int.cast_ofNat_Int, pull_ite, Bool.false_eq, Bool.not_eq_false, ne_eq, Int.reduceEq, not_false_eq_true, iff_false, Nat.not_lt, right_eq_ite_iff, Nat.zero_ne_one, imp_false]) | (simp_all only [List.flatten_append, List.flatten_cons, pull_add, ↓reduceIte, Nat.reduceLeDiff, Int.cast_ofNat_Int, pull_ite, Bool.true_eq, Bool.not_eq_true, Bool.false_eq_true, ne_eq, Int.reduceEq, not_false_eq_true, iff_true])
        rw [← hgt]
        exact ((hr1.tick 1).tick 1).tick 1
      · simp only [tick_steps, Nat.add_le_add_iff_right]; omega

theorem cmp_spec_t {L I J K GO GT : Nat} {P R : List (List Bool)} {X Y : List Bool}
    (hP : Bytes P) (hX : X.length = 8) (hY : Y.length = 8) (hJ : J = 8 * P.length)
    (hK : K = J + 8) (s : State) (hs : Is L I J K GO GT (P ++ X :: Y :: R).flatten s) :
    ∃ t, Big compare s t ∧
      Is L I J K GO (if ofBits Y < ofBits X then 1 else 0) (P ++ X :: Y :: R).flatten t ∧
      t.steps ≤ s.steps + 71 := by
  obtain ⟨u, hu, hu1, hu8, hu9, hus⟩ : ∃ u,
      Big (Stmt.block [.op (.copy 8 4), .op (.copy 9 4), Stmt.rep 8 (.op (.inc 9)),
        .op (.const 7 0)]) s u ∧
      Is L I J K GO 0 (P ++ X :: Y :: R).flatten u ∧
      u.regs 8 = .num (J + 8) ∧ u.regs 9 = .num (K + 8) ∧ u.steps = s.steps + 11 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨v8, h11⟩, ⟨v9, h12⟩, ⟨v10, h13⟩,
      ⟨v11, h14⟩, ⟨v12, h15⟩, h16⟩ := hs
    refine ⟨?t, ?big, ?is, ?r8, ?r9, ?st⟩
    case big => big_auto_t
    case is => constructor <;> simp_all only [List.flatten_append, List.flatten_cons, exec, Op.instr, State.next, setReg, Nat.reduceEqDiff, ↓reduceIte, pull_add_one, Int.cast_ofNat_Int, reduceCtorEq, Nat.succ_ne_self, Val.num.injEq, exists_eq']
    all_goals simp_all only [List.flatten_append, List.flatten_cons, exec, Op.instr, State.next, setReg, Nat.reduceEqDiff, ↓reduceIte, pull_add_one, Int.cast_ofNat_Int, Nat.succ_ne_self, pull_add_eight, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff] <;> omega
  obtain ⟨t, ht, ht1, hts⟩ := cmp_loop_t hP hX hY hJ hK 8 (by omega)
    (by rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]) u hu1 hu8 hu9
  exact ⟨t, Big.block_append hu (Big.block_cons ht (Big.skip _)), ht1, by omega⟩

theorem inner_loop_t {L I : Nat} {Pre : List (List Bool)} (hPre : Bytes Pre) :
    ∀ (B A : List (List Bool)) (v : List Bool) (J K GT : Nat) (s : State),
      Bytes A → Bytes B → v.length = 8 →
      Sorted (A ++ B) → (∀ a ∈ A, ofBits a < ofBits v) →
      J = 8 * (Pre.length + A.length) → K = J + 8 →
      L = 8 * (Pre.length + A.length + 1 + B.length) →
      Is L I J K 1 GT (Pre ++ A ++ v :: B).flatten s →
      ∃ t S J' K' GO' GT', Big moveRight s t ∧ S.Perm (A ++ v :: B) ∧ Sorted S ∧
        Is L I J' K' GO' GT' (Pre ++ S).flatten t ∧ t.steps ≤ s.steps + 153 * B.length + 79 := by
  intro B
  induction B with
  | nil =>
    intro A v J K GT s hA _ hv hAB hlt hJ hK hL hs
    obtain ⟨r, hr, hr1, hrs⟩ := go0_spec _ ((hs.tick 1).tick 1)
    have hite : Big moveStep (Lang.tick s 1) r :=
      Big.ite_eq_true (by simpa only [tick_regs] using hs.r4) (by simpa only [tick_regs] using hs.r1) (by simp only [List.length_nil, Nat.add_zero] at hL; omega) hr
    have hdone : Big moveRight (Lang.tick r 1) (Lang.tick (Lang.tick r 1) 2) :=
      Big.loop_eq_done (by simpa only [tick_status] using hr1.status) (by simpa only [tick_regs, Int.cast_ofNat_Int] using hr1.r5)
        (by simpa only [tick_regs] using hr1.r6) (by omega)
    refine ⟨_, A ++ v :: [], J, K, 0, GT,
      Big.loop_eq_step hs.r5 hs.r6 rfl hite hdone,
      List.Perm.refl _, sorted_insert_stop (by simpa only [List.append_nil] using hAB) hlt (by simp only [List.head?_nil, Option.mem_def, reduceCtorEq, false_implies, implies_true]), ?_, ?_⟩
    · simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using (hr1.tick 1).tick 2
    · simp only [tick_steps, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.add_le_add_iff_right] at hrs ⊢ ⊢; omega
  | cons Y B' ih =>
    intro A v J K GT s hA hB hv hAB hlt hJ hK hL hs
    have hY : Y.length = 8 := hB Y (by simp only [List.mem_cons, true_or])
    have hB' : Bytes B' := fun b hb => hB b (by simp only [List.mem_cons, hb, or_true])
    have hPA : Bytes (Pre ++ A) := hPre.append hA
    have hcells : (Pre ++ A ++ v :: Y :: B').flatten = ((Pre ++ A) ++ v :: Y :: B').flatten := by
      rw [List.append_assoc]
    rw [hcells] at hs
    have hs2 := (hs.tick 1).tick 1
    obtain ⟨c, hc, hc1, hcs⟩ := cmp_spec_t hPA hv hY (by simp only [List.length_append]; omega) hK _ hs2
    by_cases hYv : ofBits Y < ofBits v
    · -- swap and go on
      simp only [hYv, ite_true] at hc1
      obtain ⟨w, hw, hw1, hws⟩ := swap_spec hPA hB' hv hY (by simp only [List.length_append]; omega) hK _ (hc1.tick 1)
      have hsw : Big (Stmt.ite (.eq 7 6) swap (.op (.const 5 0))) c w :=
        Big.ite_eq_true hc1.r7 hc1.r6 rfl hw
      have he : Big (Stmt.block [compare, Stmt.ite (.eq 7 6) swap (.op (.const 5 0))])
          (Lang.tick (Lang.tick s 1) 1) w := Big.block_cons hc (Big.block_cons hsw (Big.skip _))
      have hbody : Big moveStep (Lang.tick s 1) (Lang.tick w 1) :=
        Big.ite_eq_false (by simpa only [tick_regs] using hs.r4) (by simpa only [tick_regs] using hs.r1)
          (by simp only [List.length_cons] at hL; omega) he
      have hcells' : ((Pre ++ A) ++ Y :: v :: B').flatten = (Pre ++ (A ++ [Y]) ++ v :: B').flatten := by
        simp only [List.append_assoc, List.flatten_append, List.flatten_cons, List.cons_append, List.nil_append]
      rw [hcells'] at hw1
      obtain ⟨t, S, J', K', GO', GT', ht, hSp, hSs, ht1, hts⟩ :=
        ih (A ++ [Y]) v K (K + 8) 1 (Lang.tick (Lang.tick w 1) 1)
          (hA.append (Bytes.cons hY (fun _ h => by simp only [List.not_mem_nil] at h))) hB' hv
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAB)
          (by
            intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hlt a ha
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hYv)
          (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]; omega) rfl (by simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add] at hL ⊢ ⊢; omega) ((hw1.tick 1).tick 1)
      refine ⟨t, S, J', K', GO', GT',
        Big.loop_eq_step hs.r5 hs.r6 rfl hbody ht, ?_, hSs, ht1, ?_⟩
      · refine hSp.trans ?_
        simp only [List.append_assoc, List.singleton_append]
        exact List.Perm.append_left A (List.Perm.swap v Y B')
      · simp only [tick_steps, List.length_cons] at hts hws hcs ⊢ ⊢; omega
    · -- stop here
      simp only [hYv, ite_false] at hc1
      obtain ⟨r, hr, hr1, hrs⟩ := go0_spec _ (hc1.tick 1)
      have hno : Big (Stmt.ite (.eq 7 6) swap (.op (.const 5 0))) c (Lang.tick r 1) :=
        Big.ite_eq_false hc1.r7 hc1.r6 (by omega) hr
      have he : Big (Stmt.block [compare, Stmt.ite (.eq 7 6) swap (.op (.const 5 0))])
          (Lang.tick (Lang.tick s 1) 1) (Lang.tick r 1) :=
        Big.block_cons hc (Big.block_cons hno (Big.skip _))
      have hbody : Big moveStep (Lang.tick s 1) (Lang.tick (Lang.tick r 1) 1) :=
        Big.ite_eq_false (by simpa only [tick_regs] using hs.r4) (by simpa only [tick_regs] using hs.r1)
          (by simp only [List.length_cons] at hL; omega) he
      have hdone : Big moveRight (Lang.tick (Lang.tick (Lang.tick r 1) 1) 1)
          (Lang.tick (Lang.tick (Lang.tick (Lang.tick r 1) 1) 1) 2) :=
        Big.loop_eq_done (by simpa only [tick_status] using hr1.status) (by simpa only [tick_regs, Int.cast_ofNat_Int] using hr1.r5)
          (by simpa only [tick_regs] using hr1.r6) (by omega)
      refine ⟨_, A ++ v :: Y :: B', J, K, 0, 0,
        Big.loop_eq_step hs.r5 hs.r6 rfl hbody hdone,
        List.Perm.refl _, sorted_insert_stop hAB hlt (by simpa only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', Nat.not_lt] using hYv), ?_, ?_⟩
      · have := ((((hr1.tick 1).tick 1).tick 1).tick 2)
        rwa [List.append_assoc] at this
      · simp only [tick_steps, List.length_cons, Nat.add_le_add_iff_right] at hrs hcs ⊢ ⊢; omega

theorem outer_loop_t (x : List (List Bool)) (hx : Bytes x) :
    ∀ i (S : List (List Bool)) (s : State) (J K GO GT : Nat), i ≤ x.length →
      S.Perm (x.drop i) → Sorted S →
      Is (8 * x.length) (8 * i) J K GO GT (x.take i ++ S).flatten s →
      ∃ t S' J' K' GO' GT', Big outer s t ∧ S'.Perm x ∧ Sorted S' ∧
        Is (8 * x.length) 0 J' K' GO' GT' S'.flatten t ∧
        t.steps ≤ s.steps + i * (153 * x.length + 100) + 1 := by
  intro i
  induction i with
  | zero =>
    intro S s J K GO GT _ hp hS hs
    refine ⟨Lang.tick s 1, S, J, K, GO, GT, Big.loop_ne_done hs.status hs.r2 hs.r13 rfl,
      by simpa only [List.drop_zero] using hp, hS, by simpa only [Nat.mul_zero, List.take_zero, List.nil_append] using hs.tick 1, by simp only [tick_steps, Nat.zero_mul, Nat.add_zero, Std.le_refl]⟩
  | succ i ih =>
    intro S s J K GO GT hi hp hS hs
    have hix : i < x.length := by omega
    have hlen : S.length = x.length - (i + 1) := by rw [hp.length_eq]; simp only [List.length_drop]
    have hSb : Bytes S := Bytes.of_perm hp (fun b hb => hx b (List.mem_of_mem_drop hb))
    have hTb : Bytes (x.take i) := fun b hb => hx b (List.mem_of_mem_take hb)
    have hv : x[i].length = 8 := hx _ (List.getElem_mem hix)
    obtain ⟨u, hu, hu1, hus⟩ := start_outer (hs.tick 1) (by omega)
    have hcells : (x.take (i + 1) ++ S).flatten = (x.take i ++ [] ++ x[i] :: S).flatten := by
      have htk : x.take (i + 1) = x.take i ++ [x[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hix]; rfl
      rw [htk]; simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [hcells, show 8 * (i + 1) - 8 = 8 * i by omega] at hu1
    obtain ⟨t, S', J', K', GO', GT', ht, hSp, hSs, ht1, hts⟩ :=
      inner_loop_t hTb S [] x[i] (8 * i) (8 * i + 8) GT u (fun _ h => by simp only [List.not_mem_nil] at h) hSb hv
        (by simpa only [List.nil_append] using hS) (by simp only [List.not_mem_nil, false_implies, implies_true]) (by simp only [List.length_take, List.length_nil, Nat.add_zero]; omega) rfl (by simp only [List.length_take, List.length_nil, Nat.add_zero]; omega) hu1
    have hp' : S'.Perm (x.drop i) := by
      rw [List.drop_eq_getElem_cons hix]
      exact hSp.trans (List.Perm.cons _ hp)
    obtain ⟨w, S'', J'', K'', GO'', GT'', hw, hSp', hSs', hw1, hws⟩ :=
      ih S' (Lang.tick t 1) J' K' GO' GT' (by omega) hp' hSs (ht1.tick 1)
    have hbody : Big insertNext (Lang.tick s 1) t :=
      Big.block_append hu (Big.block_cons ht (Big.skip _))
    refine ⟨w, S'', J'', K'', GO'', GT'', Big.loop_ne_step hs.r2 hs.r13 (by omega) hbody hw,
      hSp', hSs', hw1, ?_⟩
    have : S.length ≤ x.length := by omega
    simp only [tick_steps] at hus hws hts
    have h153 : 153 * S.length ≤ 153 * x.length := Nat.mul_le_mul_left _ this
    rw [Nat.succ_mul]
    omega

theorem body_spec_t (x : List (List Bool)) (hx : Bytes x) :
    ∃ t S, Big reference.main (init x) t ∧ S.Perm x ∧ Sorted S ∧ t.regs 0 = .vec 0 ∧
      t.heap = [S.flatten] ∧ t.steps ≤ x.length * (153 * x.length + 100) + 15 := by
  have hlen := length_flatten_bytes hx
  obtain ⟨u, hu, hu1, hus⟩ : ∃ u, Big (Stmt.block (defs ++ [.op (.copy 2 1)])) (init x) u ∧
      Is (8 * x.length) (8 * x.length) 0 0 0 0 (x.take x.length ++ []).flatten u ∧
      u.steps = 14 := by
    simp only [List.take_length, List.append_nil, defs, List.cons_append, List.nil_append]
    refine ⟨?t, ?big, ?is, ?st⟩
    case big =>
      repeat' first
        | exact Big.skip _
        | (apply Big.op
           simp only [exec, Op.instr, State.cells?, init, State.init, initRegs, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, State.next, List.length_flatten, Nat.reduceAdd, Int.cast_ofNat_Int, setReg, Nat.reduceEqDiff])
        | apply Big.block_cons
    case is =>
      constructor <;> simp only [exec, Op.instr, State.next, State.cells?, init, State.init, initRegs, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, Nat.reduceAdd, Int.cast_ofNat_Int, setReg, Nat.reduceEqDiff, hlen, reduceCtorEq, Nat.zero_ne_one, Nat.succ_ne_self, Val.num.injEq, exists_eq']
    case st => simp only [exec, Op.instr, State.next, State.cells?, init, State.init, initRegs, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, List.length_flatten, Nat.reduceAdd, Int.cast_ofNat_Int, setReg, Nat.reduceEqDiff]
  obtain ⟨t, S, J, K, GO, GT, ht, hSp, hSs, ht1, hts⟩ :=
    outer_loop_t x hx x.length [] u 0 0 0 0 (Nat.le_refl _) (by simp only [List.drop_length, List.Perm.refl]) (by simp only [Sorted, List.Pairwise.nil]) hu1
  refine ⟨t, S, ?_, hSp, hSs, ht1.r0, ht1.heap, by omega⟩
  rw [reference_main, show defs ++ [.op (.copy 2 1), outer] = (defs ++ [.op (.copy 2 1)]) ++ [outer]
    by simp only [List.append_assoc, List.cons_append, List.nil_append]]
  exact Big.block_append hu (Big.block_cons ht (Big.skip _))

/-- The reference program sorts every list of bytes in at most
`153 n² + 100 n + 16` steps. -/
theorem reference_spec_t (x : List (List Bool)) (hx : Bytes x) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 153 * x.length * x.length + 100 * x.length + 16 ∧
      Correct x (run reference.code f (init x)) := by
  obtain ⟨t, S, ht, hSp, hSs, h0, hheap, hts⟩ := body_spec_t x hx
  obtain ⟨f, hf, hfs, hfr, hfh⟩ := Program.run ht rfl rfl
  refine ⟨f, hf, ?_, 0, S, by rw [hfr, h0], by rw [hfh, hheap]; rfl, hSp, hSs⟩
  rw [hfs]
  have : x.length * (153 * x.length + 100) = 153 * x.length * x.length + 100 * x.length := by
    rw [Nat.mul_add, Nat.mul_comm x.length (153 * x.length), Nat.mul_comm x.length 100]
  omega


theorem certificate : Certified problem reference 575 1 :=
  certify_of_quadratic reference 153 100 16 (by decide +kernel) (by decide +kernel) reference_spec_t

end BetterBoundSubmission
