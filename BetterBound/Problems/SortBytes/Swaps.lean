import BetterBound.SchemeSyntax
import BetterBound.Space
import BetterBound.Problems.SortBytes.Lists

set_option linter.unusedSimpArgs false

/-!
# Comparing and swapping neighbouring bytes

The pieces that the sorting programs for `sort-bytes` and
`sort-bytes-low-memory` share, with their proofs: how the input is placed in the
machine, what a correct answer is, and two procedures that work on two
neighbouring bytes of the input vector. `compare` finds whether the first is the
larger, by comparing their bits from the top down. `swap` exchanges them, bit by
bit, and moves on by one byte.

The proofs name registers by number, in the order the programs name their
variables: 0 `xs`, the vector; 1 `len`, its length in bits; 2 `next`; 3
`mover`, the start of the first byte; 4 `after`, the start of the byte after it;
5 `one`; 6 `bigger`; 7 `i` and 8 `j`, positions; 9 `bit-a` and 10 `bit-b`, bits
read; 11 `zero`, which is never set. A program that uses these pieces declares
its variables in this order.
-/

namespace BetterBound.Problems.SortBytes

open BetterBound BetterBound.Lang BetterBound.Scheme

/-! ## Whole numbers in the proofs

The machine's numbers are integers, and every number in this program is the
cast of a natural number. These rules keep casts outside, as `↑(a + b)`, so
that `Int.toNat` of a register comes out as the natural number again. They are
used only in this file, and in proofs that copy its style: such a proof repeats
the two `attribute` lines below. -/

theorem pull_add (a b : Nat) : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
theorem pull_add_one (a : Nat) : (a : Int) + 1 = ((a + 1 : Nat) : Int) := by omega
theorem pull_add_eight (a : Nat) : (a : Int) + 8 = ((a + 8 : Nat) : Int) := by omega
theorem pull_mul (a b : Nat) : (a : Int) * (b : Int) = ((a * b : Nat) : Int) := by
  rw [Int.natCast_mul]
theorem pull_eight_mul (a : Nat) : (8 : Int) * (a : Int) = ((8 * a : Nat) : Int) := by
  omega
theorem pull_sub_one (a : Nat) : ((a + 1 : Nat) : Int) - 1 = (a : Int) := by omega
theorem pull_ite (c : Prop) [Decidable c] :
    (if c then (1 : Int) else 0) = ((if c then 1 else 0 : Nat) : Int) := by
  split <;> rfl
theorem natCast_eq_one (n : Nat) : (n : Int) = 1 ↔ n = 1 := by omega
theorem ite_eq_one (c : Prop) [Decidable c] : (if c then 1 else 0 : Nat) = 1 ↔ c := by
  split <;> simp_all
theorem ite_eq_zero (c : Prop) [Decidable c] : (if c then 1 else 0 : Nat) = 0 ↔ ¬c := by
  split <;> simp_all
theorem pull_add_succ_sub_one (a b : Nat) :
    ((a + (b + 1) : Nat) : Int) - 1 = ((a + b : Nat) : Int) := by omega

attribute [-simp] Int.natCast_add Int.natCast_mul
attribute [local simp] Int.natCast_nonneg pull_add pull_add_one pull_add_eight pull_mul pull_eight_mul pull_sub_one pull_ite natCast_eq_one ite_eq_one ite_eq_zero pull_add_succ_sub_one


/-! ## The shared procedures, as the statements they translate to

The Scheme text of `compare-loop`, `compare`, `swap-loop` and `swap` is in the
programs that use them (`Reference.lean`). -/
/-- The start of a round of `compare-loop`: read the next two bits down. -/
def readBits : List Stmt := [.op (.dec 7), .op (.dec 8), .op (.read 9 0 7), .op (.read 10 0 8)]

/-- `compare-loop`. -/
def compareLoop : Stmt := .fix (.ite (.ne 7 3)
  (Stmt.block (readBits ++ [.ite (.eq 9 10) .again (.op (.copy 6 9))])) .skip)

/-- `compare`. -/
def compare : Stmt := Stmt.block [.op (.copy 7 4), .op (.copy 8 4), Stmt.rep 8 (.op (.inc 8)),
  .op (.const 6 0), compareLoop]

/-- One round of `swap-loop`: exchange one bit of the two bytes. -/
def swapBit : List Stmt := [.op (.read 9 0 7), .op (.read 10 0 8), .op (.write 0 7 10),
  .op (.write 0 8 9), .op (.inc 7), .op (.inc 8)]

/-- `swap-loop`. -/
def swapLoop : Stmt := .fix (.ite (.ne 7 4) (Stmt.block (swapBit ++ [.again])) .skip)

/-- `swap`. -/
def swap : Stmt := Stmt.block [.op (.copy 7 3), .op (.copy 8 4), swapLoop, .op (.copy 3 4),
  Stmt.rep 8 (.op (.inc 4))]


/-- Register 0 refers to vector 0, the input; every other register holds 0. -/
def initRegs : Reg → Val := fun r => if r = 0 then .vec 0 else .num 0

/-- The machine state at the start of a run on the bytes `x`. -/
def init (x : List (List Bool)) : State := State.init initRegs [x.flatten]

/-- A final state is correct if register 0 refers to a vector holding the input
bytes in order of their values. -/
def Correct (x : List (List Bool)) (s : State) : Prop :=
  ∃ id out, s.regs 0 = .vec id ∧ s.heap[id]? = some out.flatten ∧ out.Perm x ∧ Sorted out

/-- What the program keeps in its registers. -/
structure Is (L I J K GT : Nat) (cells : List Bool) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = [cells]
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num L
  r2 : s.regs 2 = .num I
  r3 : s.regs 3 = .num J
  r4 : s.regs 4 = .num K
  r5 : s.regs 5 = .num 1
  r6 : s.regs 6 = .num GT
  r7 : ∃ v, s.regs 7 = .num v
  r8 : ∃ v, s.regs 8 = .num v
  r9 : ∃ v, s.regs 9 = .num v
  r10 : ∃ v, s.regs 10 = .num v
  r11 : s.regs 11 = .num 0
  /-- No vector has been made. -/
  made : s.made = 0
  /-- Every number so far has at most as many digits as `L + 8`. -/
  wide : s.widest ≤ (toBits (L + 8)).length
  bI : I ≤ L
  bJ : J ≤ L
  bK : K ≤ L

theorem Is.tick {L I J K GT : Nat} {cells : List Bool} {s : State}
    (h : Is L I J K GT cells s) (k : Nat) : Is L I J K GT cells (Lang.tick s k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-- Close the goals `(Val.num n).width ≤ (toBits M).length` that are left when a
proof keeps `Is.wide`, by showing that `n` is at most `M`. -/
macro "wide_auto" : tactic => `(tactic| (repeat' (first
  | apply And.intro
  | (apply Val.width_num_le
     try simp only [Int.natAbs_cast, Int.natAbs_ofNat, Int.natAbs_zero, Int.natAbs_one]
     first | omega | (split <;> omega)))))

/-- Solve `Big c s ?t` for straight-line `c`. -/
macro "big_auto" : tactic => `(tactic| (repeat' first
  | exact Big.skip _
  | (apply Big.op; simp_all [Op.instr, exec, State.next, State.cells?, setReg])
  | apply Big.block_cons
  | apply Big.seq))

/-- `big_auto` with only the hypotheses as simp lemmas, for large contexts. -/
macro "big_auto'" : tactic => `(tactic| (repeat' first
  | exact Big.skip _
  | (apply Big.op; simp [*, Op.instr, exec, State.next, State.cells?, setReg])
  | apply Big.block_cons
  | apply Big.seq))

theorem getElem?_flatten_next {P R : List (List Bool)} {X Y : List Bool} (hP : Bytes P)
    (hX : X.length = 8) (t : Nat) (ht : t < Y.length) :
    (P ++ X :: Y :: R).flatten[8 * P.length + 8 + t]? = Y[t]? := by
  have h := getElem?_flatten_mid (P := P ++ [X]) (R := R) (X := Y)
    (hP.append (Bytes.cons hX (fun _ h => by simp at h))) t ht
  simp only [List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append] at h
  rw [← h]; congr 1

theorem cmp_loop {L I J K : Nat} {P R : List (List Bool)} {X Y : List Bool}
    (hP : Bytes P) (hX : X.length = 8) (hY : Y.length = 8) (hJ : J = 8 * P.length)
    (hK : K = J + 8) :
    ∀ b, b ≤ 8 → X.drop b = Y.drop b → ∀ s, Is L I J K 0 (P ++ X :: Y :: R).flatten s →
      s.regs 7 = .num (J + b) → s.regs 8 = .num (K + b) →
      ∃ t, Big compareLoop s t ∧
        Is L I J K (if ofBits Y < ofBits X then 1 else 0) (P ++ X :: Y :: R).flatten t ∧
        t.steps ≤ s.steps + 7 * b + 9 := by
  intro b
  induction b with
  | zero =>
    intro _ hd s hs hi _
    have hXY : X = Y := by simpa using hd
    subst hXY
    refine ⟨Lang.tick s 1, Big.fix_done (Big.ite_ne_false hi hs.r3 (by omega) (Big.skip _)),
      ?_, by simp⟩
    simpa using hs.tick 1
  | succ b ih =>
    intro hb hd s hs hi hj
    have hbX : b < X.length := by omega
    have hbY : b < Y.length := by omega
    have hrx : (P ++ X :: Y :: R).flatten[J + b]? = some X[b] := by
      rw [hJ, getElem?_flatten_mid hP b hbX, List.getElem?_eq_getElem hbX]
    have hry : (P ++ X :: Y :: R).flatten[K + b]? = some Y[b] := by
      rw [hK, hJ, getElem?_flatten_next hP hX b hbY, List.getElem?_eq_getElem hbY]
    have hs3 := hs.r3
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, ⟨v9, h12⟩, ⟨v10, h13⟩, h14, hm, hw, hbI, hbJ, hbK⟩ := hs
    -- the four instructions before the test of the bits
    obtain ⟨u, hu, hu1, hu7, hu8, hu9, hu10, hus⟩ : ∃ u,
        Big (Stmt.block readBits) (Lang.tick s 1) u ∧
        Is L I J K 0 (P ++ X :: Y :: R).flatten u ∧
        u.regs 7 = .num (J + b) ∧ u.regs 8 = .num (K + b) ∧
        u.regs 9 = .num (if X[b] then 1 else 0) ∧ u.regs 10 = .num (if Y[b] then 1 else 0) ∧
        u.steps = s.steps + 5 := by
      refine ⟨?t, ?big, ?is, ?r7, ?r8, ?r9, ?r10, ?st⟩
      case big => simp only [readBits]; big_auto
      case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg, Lang.tick] <;> try wide_auto
      all_goals simp_all [exec, State.next, State.cells?, setReg, Lang.tick] <;> omega
    have hd' : X.drop (b + 1) = Y.drop (b + 1) := hd
    have hne : ((J + (b + 1) : Nat) : Int) ≠ (J : Int) := by omega
    by_cases hxy : X[b] = Y[b]
    · -- equal bits: carry on one bit lower
      have hite : BigK (Stmt.ite (.eq 9 10) .again (.op (.copy 6 9))) u
          (Lang.tick (Lang.tick u 1) 1) true :=
        BigK.ite_eq_true hu9 hu10 (by rw [hxy]) (BigK.again _ (by simpa using hu1.status))
      have hbody : BigK (Stmt.ite (.ne 7 3)
          (Stmt.block (readBits ++ [.ite (.eq 9 10) .again (.op (.copy 6 9))])) .skip) s
          (Lang.tick (Lang.tick u 1) 1) true :=
        BigK.ite_ne_true (by simpa using hi) hs3 (by omega) (BigK.block_snoc hu hite)
      have hdb : X.drop b = Y.drop b :=
        drop_eq_of_getElem? (by omega) hd' hbX
          (by rw [List.getElem?_eq_getElem hbX, List.getElem?_eq_getElem hbY, hxy])
      obtain ⟨t, ht, hti, hts⟩ := ih (by omega) hdb (Lang.tick (Lang.tick u 1) 1)
        ((hu1.tick 1).tick 1) (by simpa using hu7) (by simpa using hu8)
      refine ⟨t, Big.fix_again hbody ht, hti, ?_⟩
      simp at hts; omega
    · -- the first differing bit decides
      have hcp : Big (.op (.copy 6 9)) (Lang.tick u 1)
          (exec (Op.copy 6 9).instr (Lang.tick u 1)) :=
        Big.op _ _ (by simp [exec, State.next, hu1.status])
      have hr1 : Is L I J K (if X[b] then 1 else 0) (P ++ X :: Y :: R).flatten
          (exec (Op.copy 6 9).instr (Lang.tick u 1)) := by
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
          g19⟩ := hu1
        constructor <;> simp_all [exec, State.next, State.cells?, setReg, Lang.tick, Op.instr] <;> try wide_auto
        all_goals split <;> simp
      have hne' : (if X[b] then (1 : Int) else 0) ≠ (if Y[b] then 1 else 0) := by
        cases hx : X[b] <;> cases hy : Y[b] <;> simp_all
      have hite := BigK.ite_eq_false (t := Stmt.again) hu9 hu10 hne' hcp
      have hbody := BigK.ite_ne_true (e := Stmt.skip) (by simpa using hi) hs3 (by omega)
        (BigK.block_snoc hu hite)
      refine ⟨_, Big.fix_done hbody, ?_, ?_⟩
      · have hlt := lt_iff_of_top (by omega) hbX hd' (List.getElem?_eq_getElem hbX)
          (List.getElem?_eq_getElem hbY) hxy
        have hgt : (if X[b] then 1 else 0) = (if ofBits Y < ofBits X then 1 else 0) := by
          cases hx : X[b] <;> simp_all
        rw [← hgt]
        simpa using (hr1.tick 1).tick 1
      · simp [exec, State.next, Op.instr]; omega

theorem cmp_spec {L I J K GT : Nat} {P R : List (List Bool)} {X Y : List Bool}
    (hP : Bytes P) (hX : X.length = 8) (hY : Y.length = 8) (hJ : J = 8 * P.length)
    (hK : K = J + 8) (s : State) (hs : Is L I J K GT (P ++ X :: Y :: R).flatten s) :
    ∃ t, Big compare s t ∧
      Is L I J K (if ofBits Y < ofBits X then 1 else 0) (P ++ X :: Y :: R).flatten t ∧
      t.steps ≤ s.steps + 76 := by
  obtain ⟨u, hu, hu1, hu7, hu8, hus⟩ : ∃ u,
      Big (Stmt.block [.op (.copy 7 4), .op (.copy 8 4), Stmt.rep 8 (.op (.inc 8)),
        .op (.const 6 0)]) s u ∧
      Is L I J K 0 (P ++ X :: Y :: R).flatten u ∧
      u.regs 7 = .num (J + 8) ∧ u.regs 8 = .num (K + 8) ∧ u.steps = s.steps + 11 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, ⟨v9, h12⟩,
      ⟨v10, h13⟩, h14, hm, hw, hbI, hbJ, hbK⟩ := hs
    refine ⟨?t, ?big, ?is, ?r7, ?r8, ?st⟩
    case big => big_auto
    case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg] <;> try wide_auto
    all_goals simp_all [exec, State.next, State.cells?, setReg] <;> omega
  obtain ⟨t, ht, ht1, hts⟩ := cmp_loop hP hX hY hJ hK 8 (by omega)
    (by rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]) u hu1 hu7 hu8
  exact ⟨t, Big.block_append hu (Big.block_cons ht (Big.skip _)), ht1, by omega⟩

theorem set_flatten_next {P R : List (List Bool)} {X Y : List Bool} (hP : Bytes P)
    (hX : X.length = 8) (t : Nat) (c : Bool) (ht : t < Y.length) :
    (P ++ X :: Y :: R).flatten.set (8 * P.length + 8 + t) c =
      (P ++ X :: Y.set t c :: R).flatten := by
  have h := set_flatten_mid (P := P ++ [X]) (R := R) (X := Y)
    (hP.append (Bytes.cons hX (fun _ h => by simp at h))) t c ht
  simp only [List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append] at h
  rw [← h]; congr 1

theorem swap_step {L I J K GT k : Nat} {cells₀ cells₁ cells₂ : List Bool} {bx by' : Bool}
    (s : State) (hs : Is L I J K GT cells₀ s) (hk : k < 8) (hJK : J + 8 ≤ K)
    (hi : s.regs 7 = .num (J + k)) (hj : s.regs 8 = .num (K + k))
    (hrx : cells₀[J + k]? = some bx) (hry : cells₀[K + k]? = some by')
    (hl1 : J + k < cells₀.length) (hl2 : K + k < cells₁.length)
    (hw1 : cells₀.set (J + k) by' = cells₁) (hw2 : cells₁.set (K + k) bx = cells₂) :
    ∃ u, Big (Stmt.block swapBit) s u ∧ Is L I J K GT cells₂ u ∧
      u.regs 7 = .num (J + (k + 1)) ∧ u.regs 8 = .num (K + (k + 1)) ∧
      u.steps = s.steps + 6 := by
  have hrx' : cells₀[J + k] = bx := by
    rw [List.getElem?_eq_getElem hl1] at hrx; simpa using hrx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, ⟨v9, h12⟩, ⟨v10, h13⟩, h14, hm, hw, hbI, hbJ, hbK⟩ := hs
  refine ⟨?t, ?big, ?is, ?r7, ?r8, ?st⟩
  case big => simp only [swapBit]; big_auto'
  case is =>
    constructor <;> simp [*, exec, State.next, State.cells?, setReg] <;> try wide_auto
  all_goals simp [*, exec, State.next, State.cells?, setReg] <;> omega

theorem swap_loop {L I J K GT : Nat} {P R : List (List Bool)} {X Y : List Bool}
    (hP : Bytes P) (hR : Bytes R) (hX : X.length = 8) (hY : Y.length = 8)
    (hJ : J = 8 * P.length) (hK : K = J + 8) :
    ∀ d k, k + d = 8 → ∀ s,
      Is L I J K GT (P ++ mixed X Y k :: mixed Y X k :: R).flatten s →
      s.regs 7 = .num (J + k) → s.regs 8 = .num (K + k) →
      ∃ t, Big swapLoop s t ∧
        Is L I J K GT (P ++ Y :: X :: R).flatten t ∧ t.steps = s.steps + 8 * d + 1 := by
  intro d
  induction d with
  | zero =>
    intro k hk s hs hi _
    have hk8 : k = 8 := by omega
    subst hk8
    rw [mixed_eight hX hY, mixed_eight hY hX] at hs
    exact ⟨Lang.tick s 1, Big.fix_done (Big.ite_ne_false hi hs.r4 (by omega) (Big.skip _)),
      hs.tick 1, by simp⟩
  | succ d ih =>
    intro k hk s hs hi hj
    have hk8 : k < 8 := by omega
    have hmx := length_mixed hX hY k
    have hmy := length_mixed hY hX k
    have hkx : k < X.length := by omega
    have hky : k < Y.length := by omega
    have hrx : (P ++ mixed X Y k :: mixed Y X k :: R).flatten[J + k]? = some X[k] := by
      rw [hJ, getElem?_flatten_mid hP k (by omega), getElem?_mixed hX hY hk8,
        List.getElem?_eq_getElem hkx]
    have hry : (P ++ mixed X Y k :: mixed Y X k :: R).flatten[K + k]? = some Y[k] := by
      rw [hK, hJ, getElem?_flatten_next hP hmx k (by omega), getElem?_mixed hY hX hk8,
        List.getElem?_eq_getElem hky]
    have hlen : (P ++ mixed X Y k :: mixed Y X k :: R).flatten.length = 8 * P.length + 16 + 8 * R.length := by
      rw [length_flatten_bytes (hP.append (Bytes.cons hmx (Bytes.cons hmy hR)))]
      simp; omega
    have hw1 : (P ++ mixed X Y k :: mixed Y X k :: R).flatten.set (J + k) Y[k] =
        (P ++ mixed X Y (k + 1) :: mixed Y X k :: R).flatten := by
      rw [hJ, set_flatten_mid hP k _ (by omega),
        mixed_set hX hY hk8 _ (List.getElem?_eq_getElem hky)]
    have hw2 : (P ++ mixed X Y (k + 1) :: mixed Y X k :: R).flatten.set (K + k) X[k] =
        (P ++ mixed X Y (k + 1) :: mixed Y X (k + 1) :: R).flatten := by
      rw [hK, hJ, set_flatten_next hP (length_mixed hX hY (k + 1)) k _ (by omega),
        mixed_set hY hX hk8 _ (List.getElem?_eq_getElem hkx)]
    obtain ⟨u, hu, hu1, hu7, hu8, hus⟩ := swap_step (Lang.tick s 1) (hs.tick 1) hk8 (by omega)
      (by simpa using hi) (by simpa using hj) hrx hry (by omega)
      (by rw [← hw1, List.length_set]; omega) hw1 hw2
    have hbody : BigK (Stmt.ite (.ne 7 4) (Stmt.block (swapBit ++ [.again])) .skip) s
        (Lang.tick u 1) true :=
      BigK.ite_ne_true hi hs.r4 (by omega) (BigK.block_snoc hu (BigK.again _ hu1.status))
    obtain ⟨t, ht, ht1, hts⟩ := ih (k + 1) (by omega) (Lang.tick u 1) (hu1.tick 1)
      (by simpa using hu7) (by simpa using hu8)
    refine ⟨t, Big.fix_again hbody ht, ht1, ?_⟩
    simp at hts hus; omega

theorem swap_spec {L I J K GT : Nat} {P R : List (List Bool)} {X Y : List Bool}
    (hP : Bytes P) (hR : Bytes R) (hX : X.length = 8) (hY : Y.length = 8)
    (hJ : J = 8 * P.length) (hK : K = J + 8) (hKL : K + 8 ≤ L) (s : State)
    (hs : Is L I J K GT (P ++ X :: Y :: R).flatten s) :
    ∃ t, Big swap s t ∧ Is L I K (K + 8) GT (P ++ Y :: X :: R).flatten t ∧
      t.steps = s.steps + 76 := by
  obtain ⟨u, hu, hu1, hu7, hu8, hus⟩ : ∃ u,
      Big (Stmt.block [.op (.copy 7 3), .op (.copy 8 4)]) s u ∧
      Is L I J K GT (P ++ mixed X Y 0 :: mixed Y X 0 :: R).flatten u ∧
      u.regs 7 = .num (J + 0) ∧ u.regs 8 = .num (K + 0) ∧ u.steps = s.steps + 2 := by
    rw [mixed_zero, mixed_zero]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, ⟨v9, h12⟩,
      ⟨v10, h13⟩, h14, hm, hw, hbI, hbJ, hbK⟩ := hs
    refine ⟨?t, ?big, ?is, ?r7, ?r8, ?st⟩
    case big => big_auto
    case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg] <;> try wide_auto
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  obtain ⟨v, hv, hv1, hvs⟩ := swap_loop hP hR hX hY hJ hK 8 0 rfl u hu1 hu7 hu8
  obtain ⟨w, hw, hw1, hws⟩ : ∃ w,
      Big (Stmt.block [.op (.copy 3 4), Stmt.rep 8 (.op (.inc 4))]) v w ∧
      Is L I K (K + 8) GT (P ++ Y :: X :: R).flatten w ∧ w.steps = v.steps + 9 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, ⟨v9, h12⟩,
      ⟨v10, h13⟩, h14, hm, hw, hbI, hbJ, hbK⟩ := hv1
    refine ⟨?t2, ?big2, ?is2, ?st2⟩
    case big2 => big_auto
    case is2 => constructor <;> simp_all [exec, State.next, State.cells?, setReg] <;> (try omega) <;> try wide_auto
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  refine ⟨w, ?_, hw1, by omega⟩
  exact Big.block_append (l₁ := [_, _]) hu (Big.block_cons hv hw)

end BetterBound.Problems.SortBytes
