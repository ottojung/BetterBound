import BetterBound.Scheme
import BetterBound.Problems.SortBytes.Lists

set_option linter.unusedSimpArgs false

/-!
# The reference program for `sort-bytes-v2`

Insertion sort, written in Scheme. It inserts the bytes into the sorted end of
the list one at a time, from the last byte to the first. A byte moves right past
each smaller neighbour, by comparing the two bytes from the top bit down and
swapping their bits.

The proofs below name registers by number, in the order of
`scheme_variables`: 0 `xs`, the vector; 1 `len`, its length in bits; 2 `next`,
the start of the next byte to insert; 3 `mover`, the start of the byte being
moved; 4 `after`, the start of the byte after it; 5 `going`, whether to keep
moving; 6 `one`; 7 `bigger`; 8 `i` and 9 `j`, positions; 10 `bitA` and 11
`bitB`, bits read; 12 `stop`; 13 `zero`, which is never set.
-/

namespace BetterBound.Problems.SortBytes

open BetterBound BetterBound.Lang

/-! ## The program -/

scheme_variables xs len next mover after going one bigger i j bitA bitB stop zero

/-- One bit of the comparison: step down one bit in both bytes, and stop at the
first bit where they differ, noting which byte has the 1 there. -/
def compareBit : Stmt := [scheme| (begin
  (set! i (- i 1))
  (set! j (- j 1))
  (set! bitA (vector-ref xs i))
  (set! bitB (vector-ref xs j))
  (when (not (= bitA bitB))
    (set! bigger bitA)
    (set! i mover))) ]

/-- Set `bigger` to 1 if the byte at `mover` is larger than the byte at
`after`, else to 0, by scanning the bits from the top down. -/
def compare : Stmt := [scheme| (begin
  (set! i after)
  (set! j after)
  (set! j (+ j 8))
  (set! bigger 0)
  (while (not (= i mover))
    (compareBit))) ]

/-- Exchange one bit of the two bytes. -/
def swapBit : Stmt := [scheme| (begin
  (set! bitA (vector-ref xs i))
  (set! bitB (vector-ref xs j))
  (vector-set! xs i bitB)
  (vector-set! xs j bitA)
  (set! i (+ i 1))
  (set! j (+ j 1))) ]

/-- Exchange the bytes at `mover` and `after`, then move both one byte on. -/
def swap : Stmt := [scheme| (begin
  (set! i mover)
  (set! j after)
  (set! stop after)
  (while (not (= i stop))
    (swapBit))
  (set! mover after)
  (set! after (+ after 8))) ]

/-- One round of moving a byte right: stop at the end of the list or at a
larger neighbour, and otherwise swap. -/
def moveStep : Stmt := [scheme|
  (if (= after len)
      (set! going 0)
      (begin
        (compare)
        (if (= bigger one)
            (swap)
            (set! going 0)))) ]

/-- Move the byte at `mover` right while it is larger than the next one. -/
def moveRight : Stmt := [scheme| (while (= going one) (moveStep)) ]

/-- Insert the next byte, going from the end of the list towards its start. -/
def insertNext : Stmt := [scheme| (begin
  (set! next (- next 8))
  (set! mover next)
  (set! after mover)
  (set! after (+ after 8))
  (set! going 1)
  (moveRight)) ]

/-- The reference program: insertion sort, in place. -/
def reference : Scheme := [scheme|
  (define (sortBytes xs)
    (set! len (vector-length xs))
    (set! one 1)
    (set! next len)
    (while (not (= next zero))
      (insertNext))
    xs) ]

/-- Register 0 refers to vector 0, the input; every other register holds 0. -/
def initRegs : Reg → Val := fun r => if r = 0 then .vec 0 else .num 0

/-- The machine state at the start of a run on the bytes `x`. -/
def init (x : List (List Bool)) : State := State.init initRegs [x.flatten]

/-- A final state is correct if register 0 refers to a vector holding the input
bytes in order of their values. -/
def Correct (x : List (List Bool)) (s : State) : Prop :=
  ∃ id out, s.regs 0 = .vec id ∧ s.heap[id]? = some out.flatten ∧ out.Perm x ∧ Sorted out

/-- What the program keeps in its registers. -/
structure Is (L I J K GO GT : Nat) (cells : List Bool) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = [cells]
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num L
  r2 : s.regs 2 = .num I
  r3 : s.regs 3 = .num J
  r4 : s.regs 4 = .num K
  r5 : s.regs 5 = .num GO
  r6 : s.regs 6 = .num 1
  r7 : s.regs 7 = .num GT
  r8 : ∃ v, s.regs 8 = .num v
  r9 : ∃ v, s.regs 9 = .num v
  r10 : ∃ v, s.regs 10 = .num v
  r11 : ∃ v, s.regs 11 = .num v
  r12 : ∃ v, s.regs 12 = .num v
  r13 : s.regs 13 = .num 0

theorem Is.tick {L I J K GO GT : Nat} {cells : List Bool} {s : State}
    (h : Is L I J K GO GT cells s) (k : Nat) : Is L I J K GO GT cells (Lang.tick s k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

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

theorem start_outer {L I J K GO GT : Nat} {cells : List Bool} {s : State}
    (h : Is L I J K GO GT cells s) :
    ∃ t, Big [scheme| (begin (set! next (- next 8)) (set! mover next) (set! after mover)
      (set! after (+ after 8)) (set! going 1))] s t ∧ Is L (I - 8) (I - 8) (I - 8 + 8) 1 GT cells t ∧
      t.steps = s.steps + 19 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨v8, h11⟩, ⟨v9, h12⟩, ⟨v10, h13⟩,
    ⟨v11, h14⟩, ⟨v12, h15⟩, h16⟩ := h
  refine ⟨?t, ?big, ?is, ?st⟩
  case big => big_auto
  case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg] <;> try omega
  case st => simp_all [exec, State.next, State.cells?, setReg]

theorem getElem?_flatten_next {P R : List (List Bool)} {X Y : List Bool} (hP : Bytes P)
    (hX : X.length = 8) (t : Nat) (ht : t < Y.length) :
    (P ++ X :: Y :: R).flatten[8 * P.length + 8 + t]? = Y[t]? := by
  have h := getElem?_flatten_mid (P := P ++ [X]) (R := R) (X := Y)
    (hP.append (Bytes.cons hX (fun _ h => by simp at h))) t ht
  simp only [List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append] at h
  rw [← h]; congr 1

theorem cmp_loop {L I J K GO : Nat} {P R : List (List Bool)} {X Y : List Bool}
    (hP : Bytes P) (hX : X.length = 8) (hY : Y.length = 8) (hJ : J = 8 * P.length)
    (hK : K = J + 8) :
    ∀ b, b ≤ 8 → X.drop b = Y.drop b → ∀ s, Is L I J K GO 0 (P ++ X :: Y :: R).flatten s →
      s.regs 8 = .num (J + b) → s.regs 9 = .num (K + b) →
      ∃ t, Big (Stmt.loop (.ne 8 3) compareBit) s t ∧
        Is L I J K GO (if ofBits Y < ofBits X then 1 else 0) (P ++ X :: Y :: R).flatten t ∧
        t.steps ≤ s.steps + 10 * b + 1 := by
  intro b
  induction b with
  | zero =>
    intro _ hd s hs h8 _
    have hXY : X = Y := by simpa using hd
    subst hXY
    refine ⟨Lang.tick s 1, Big.loop_ne_done hs.status h8 hs.r3 (by omega), ?_, by simp⟩
    simpa using hs.tick 1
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
      case big => big_auto
      case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg, Lang.tick]
      all_goals simp_all [exec, State.next, State.cells?, setReg, Lang.tick] <;> omega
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
        ((hu1.tick 1).tick 1) (by simpa using hu8) (by simpa using hu9)
      refine ⟨t, Big.loop_ne_step h8 h6 (by omega) hbody ht, hti, ?_⟩
      simp at hts; omega
    · -- the first differing bit decides
      obtain ⟨r, hr, hr1, hr8, hrs⟩ : ∃ r,
          Big (Stmt.block [.op (.copy 7 10), .op (.copy 8 3)]) (Lang.tick u 1) r ∧
          Is L I J K GO (if X[b] then 1 else 0) (P ++ X :: Y :: R).flatten r ∧
          r.regs 8 = .num J ∧ r.steps = u.steps + 3 := by
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, -, ⟨w9, g12⟩, ⟨w10, g13⟩,
          ⟨w11, g14⟩, ⟨w12, g15⟩, g16⟩ := hu1
        refine ⟨?t2, ?big2, ?is2, ?r82, ?st2⟩
        case big2 => big_auto
        case is2 => constructor <;> simp_all [exec, State.next, State.cells?, setReg, Lang.tick]
        all_goals simp_all [exec, State.next, State.cells?, setReg, Lang.tick] <;> omega
      have hne : (if X[b] then 1 else 0) ≠ (if Y[b] then 1 else 0) := by
        cases hx : X[b] <;> cases hy : Y[b] <;> simp_all
      have hite : Big (Stmt.ite (.ne 10 11) (Stmt.block [.op (.copy 7 10), .op (.copy 8 3)])
          .skip) u (Lang.tick r 1) := Big.ite_ne_true hu10 hu11 hne hr
      have hbody : Big compareBit (Lang.tick s 1) (Lang.tick r 1) :=
        Big.block_append hu (Big.block_cons hite (Big.skip _))
      have hdone : Big (Stmt.loop (.ne 8 3) compareBit) (Lang.tick (Lang.tick r 1) 1)
          (Lang.tick (Lang.tick (Lang.tick r 1) 1) 1) :=
        Big.loop_ne_done (by simpa using hr1.status) (by simpa using hr8)
          (by simpa using hr1.r3) rfl
      refine ⟨_, Big.loop_ne_step h8 h6 (by omega) hbody hdone, ?_, ?_⟩
      · have hlt := lt_iff_of_top (by omega) hbX hd' (List.getElem?_eq_getElem hbX)
          (List.getElem?_eq_getElem hbY) hxy
        have hgt : (if X[b] then 1 else 0) = (if ofBits Y < ofBits X then 1 else 0) := by
          cases hx : X[b] <;> simp_all
        rw [← hgt]
        exact ((hr1.tick 1).tick 1).tick 1
      · simp; omega

theorem cmp_spec {L I J K GO GT : Nat} {P R : List (List Bool)} {X Y : List Bool}
    (hP : Bytes P) (hX : X.length = 8) (hY : Y.length = 8) (hJ : J = 8 * P.length)
    (hK : K = J + 8) (s : State) (hs : Is L I J K GO GT (P ++ X :: Y :: R).flatten s) :
    ∃ t, Big compare s t ∧
      Is L I J K GO (if ofBits Y < ofBits X then 1 else 0) (P ++ X :: Y :: R).flatten t ∧
      t.steps ≤ s.steps + 92 := by
  obtain ⟨u, hu, hu1, hu8, hu9, hus⟩ : ∃ u,
      Big (Stmt.block [.op (.copy 8 4), .op (.copy 9 4), Stmt.rep 8 (.op (.inc 9)),
        .op (.const 7 0)]) s u ∧
      Is L I J K GO 0 (P ++ X :: Y :: R).flatten u ∧
      u.regs 8 = .num (J + 8) ∧ u.regs 9 = .num (K + 8) ∧ u.steps = s.steps + 11 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨v8, h11⟩, ⟨v9, h12⟩, ⟨v10, h13⟩,
      ⟨v11, h14⟩, ⟨v12, h15⟩, h16⟩ := hs
    refine ⟨?t, ?big, ?is, ?r8, ?r9, ?st⟩
    case big => big_auto
    case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg]
    all_goals simp_all [exec, State.next, State.cells?, setReg] <;> omega
  obtain ⟨t, ht, ht1, hts⟩ := cmp_loop hP hX hY hJ hK 8 (by omega)
    (by rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]) u hu1 hu8 hu9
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

theorem swap_step {L I J K GO GT k : Nat} {cells₀ cells₁ cells₂ : List Bool} {bx by' : Bool}
    (s : State) (hs : Is L I J K GO GT cells₀ s)
    (h8 : s.regs 8 = .num (J + k)) (h9 : s.regs 9 = .num (K + k)) (h12 : s.regs 12 = .num K)
    (hrx : cells₀[J + k]? = some bx) (hry : cells₀[K + k]? = some by')
    (hl1 : J + k < cells₀.length) (hl2 : K + k < cells₁.length)
    (hw1 : cells₀.set (J + k) by' = cells₁) (hw2 : cells₁.set (K + k) bx = cells₂) :
    ∃ u, Big swapBit s u ∧ Is L I J K GO GT cells₂ u ∧
      u.regs 8 = .num (J + (k + 1)) ∧ u.regs 9 = .num (K + (k + 1)) ∧
      u.regs 12 = .num K ∧ u.steps = s.steps + 6 := by
  have hrx' : cells₀[J + k] = bx := by
    rw [List.getElem?_eq_getElem hl1] at hrx; simpa using hrx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9', h10, -, -, ⟨v10, h13⟩,
    ⟨v11, h14⟩, -, h16⟩ := hs
  refine ⟨?t, ?big, ?is, ?r8, ?r9, ?r12, ?st⟩
  case big => big_auto'
  case is =>
    constructor <;> simp [*, exec, State.next, State.cells?, setReg]
  all_goals simp [*, exec, State.next, State.cells?, setReg] <;> omega

theorem swap_loop {L I J K GO GT : Nat} {P R : List (List Bool)} {X Y : List Bool}
    (hP : Bytes P) (hR : Bytes R) (hX : X.length = 8) (hY : Y.length = 8)
    (hJ : J = 8 * P.length) (hK : K = J + 8) :
    ∀ d k, k + d = 8 → ∀ s,
      Is L I J K GO GT (P ++ mixed X Y k :: mixed Y X k :: R).flatten s →
      s.regs 8 = .num (J + k) → s.regs 9 = .num (K + k) → s.regs 12 = .num K →
      ∃ t, Big (Stmt.loop (.ne 8 12) swapBit) s t ∧
        Is L I J K GO GT (P ++ Y :: X :: R).flatten t ∧ t.steps = s.steps + 8 * d + 1 := by
  intro d
  induction d with
  | zero =>
    intro k hk s hs h8 _ h12
    have hk8 : k = 8 := by omega
    subst hk8
    rw [mixed_eight hX hY, mixed_eight hY hX] at hs
    exact ⟨Lang.tick s 1, Big.loop_ne_done hs.status h8 h12 (by omega), hs.tick 1, by simp⟩
  | succ d ih =>
    intro k hk s hs h8 h9 h12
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
    obtain ⟨u, hu, hu1, hu8, hu9, hu12, hus⟩ := swap_step (Lang.tick s 1) (hs.tick 1)
      (by simpa using h8) (by simpa using h9) (by simpa using h12) hrx hry (by omega)
      (by rw [← hw1, List.length_set]; omega) hw1 hw2
    obtain ⟨t, ht, ht1, hts⟩ := ih (k + 1) (by omega) (Lang.tick u 1) (hu1.tick 1)
      (by simpa using hu8) (by simpa using hu9) (by simpa using hu12)
    refine ⟨t, Big.loop_ne_step h8 h12 (by omega) hu ht, ht1, ?_⟩
    simp at hts hus; omega

theorem swap_spec {L I J K GO GT : Nat} {P R : List (List Bool)} {X Y : List Bool}
    (hP : Bytes P) (hR : Bytes R) (hX : X.length = 8) (hY : Y.length = 8)
    (hJ : J = 8 * P.length) (hK : K = J + 8) (s : State)
    (hs : Is L I J K GO GT (P ++ X :: Y :: R).flatten s) :
    ∃ t, Big swap s t ∧ Is L I K (K + 8) GO GT (P ++ Y :: X :: R).flatten t ∧
      t.steps = s.steps + 77 := by
  obtain ⟨u, hu, hu1, hu8, hu9, hu12, hus⟩ : ∃ u,
      Big (Stmt.block [.op (.copy 8 3), .op (.copy 9 4), .op (.copy 12 4)]) s u ∧
      Is L I J K GO GT (P ++ mixed X Y 0 :: mixed Y X 0 :: R).flatten u ∧
      u.regs 8 = .num (J + 0) ∧ u.regs 9 = .num (K + 0) ∧ u.regs 12 = .num K ∧
      u.steps = s.steps + 3 := by
    rw [mixed_zero, mixed_zero]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨v8, h11⟩, ⟨v9, h12⟩, ⟨v10, h13⟩,
      ⟨v11, h14⟩, ⟨v12, h15⟩, h16⟩ := hs
    refine ⟨?t, ?big, ?is, ?r8, ?r9, ?r12, ?st⟩
    case big => big_auto
    case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg]
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  obtain ⟨v, hv, hv1, hvs⟩ := swap_loop hP hR hX hY hJ hK 8 0 rfl u hu1 hu8 hu9 hu12
  obtain ⟨w, hw, hw1, hws⟩ : ∃ w,
      Big (Stmt.block [.op (.copy 3 4), Stmt.rep 8 (.op (.inc 4))]) v w ∧
      Is L I K (K + 8) GO GT (P ++ Y :: X :: R).flatten w ∧ w.steps = v.steps + 9 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨v8, h11⟩, ⟨v9, h12⟩, ⟨v10, h13⟩,
      ⟨v11, h14⟩, ⟨v12, h15⟩, h16⟩ := hv1
    refine ⟨?t2, ?big2, ?is2, ?st2⟩
    case big2 => big_auto
    case is2 => constructor <;> simp_all [exec, State.next, State.cells?, setReg] <;> omega
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  refine ⟨w, ?_, hw1, by omega⟩
  exact Big.block_append (l₁ := [_, _, _]) hu (Big.block_cons hv hw)

theorem go0_spec {L I J K GO GT : Nat} {cells : List Bool} (s : State)
    (hs : Is L I J K GO GT cells s) :
    ∃ r, Big (.op (.const 5 0)) s r ∧ Is L I J K 0 GT cells r ∧ r.steps = s.steps + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨v8, h11⟩, ⟨v9, h12⟩, ⟨v10, h13⟩,
    ⟨v11, h14⟩, ⟨v12, h15⟩, h16⟩ := hs
  refine ⟨_, Big.op _ _ (by simp [exec, State.next, h1]), ?_, ?_⟩
  · constructor <;> simp_all [exec, State.next, State.cells?, setReg]
  · simp [exec, State.next]

theorem inner_loop {L I : Nat} {Pre : List (List Bool)} (hPre : Bytes Pre) :
    ∀ (B A : List (List Bool)) (v : List Bool) (J K GT : Nat) (s : State),
      Bytes A → Bytes B → v.length = 8 →
      Sorted (A ++ B) → (∀ a ∈ A, ofBits a < ofBits v) →
      J = 8 * (Pre.length + A.length) → K = J + 8 →
      L = 8 * (Pre.length + A.length + 1 + B.length) →
      Is L I J K 1 GT (Pre ++ A ++ v :: B).flatten s →
      ∃ t S J' K' GO' GT', Big moveRight s t ∧ S.Perm (A ++ v :: B) ∧ Sorted S ∧
        Is L I J' K' GO' GT' (Pre ++ S).flatten t ∧ t.steps ≤ s.steps + 174 * B.length + 100 := by
  intro B
  induction B with
  | nil =>
    intro A v J K GT s hA _ hv hAB hlt hJ hK hL hs
    obtain ⟨r, hr, hr1, hrs⟩ := go0_spec _ ((hs.tick 1).tick 1)
    have hite : Big moveStep (Lang.tick s 1) r :=
      Big.ite_eq_true (by simpa using hs.r4) (by simpa using hs.r1) (by simp at hL; omega) hr
    have hdone : Big moveRight (Lang.tick r 1) (Lang.tick (Lang.tick r 1) 2) :=
      Big.loop_eq_done (by simpa using hr1.status) (by simpa using hr1.r5)
        (by simpa using hr1.r6) (by omega)
    refine ⟨_, A ++ v :: [], J, K, 0, GT,
      Big.loop_eq_step hs.r5 hs.r6 rfl hite hdone,
      List.Perm.refl _, sorted_insert_stop (by simpa using hAB) hlt (by simp), ?_, ?_⟩
    · simpa [List.append_assoc] using (hr1.tick 1).tick 2
    · simp at hrs ⊢; omega
  | cons Y B' ih =>
    intro A v J K GT s hA hB hv hAB hlt hJ hK hL hs
    have hY : Y.length = 8 := hB Y (by simp)
    have hB' : Bytes B' := fun b hb => hB b (by simp [hb])
    have hPA : Bytes (Pre ++ A) := hPre.append hA
    have hcells : (Pre ++ A ++ v :: Y :: B').flatten = ((Pre ++ A) ++ v :: Y :: B').flatten := by
      rw [List.append_assoc]
    rw [hcells] at hs
    have hs2 := (hs.tick 1).tick 1
    obtain ⟨c, hc, hc1, hcs⟩ := cmp_spec hPA hv hY (by simp; omega) hK _ hs2
    by_cases hYv : ofBits Y < ofBits v
    · -- swap and go on
      simp only [hYv, ite_true] at hc1
      obtain ⟨w, hw, hw1, hws⟩ := swap_spec hPA hB' hv hY (by simp; omega) hK _ (hc1.tick 1)
      have hsw : Big (Stmt.ite (.eq 7 6) swap (.op (.const 5 0))) c w :=
        Big.ite_eq_true hc1.r7 hc1.r6 rfl hw
      have he : Big (Stmt.block [compare, Stmt.ite (.eq 7 6) swap (.op (.const 5 0))])
          (Lang.tick (Lang.tick s 1) 1) w := Big.block_cons hc (Big.block_cons hsw (Big.skip _))
      have hbody : Big moveStep (Lang.tick s 1) (Lang.tick w 1) :=
        Big.ite_eq_false (by simpa using hs.r4) (by simpa using hs.r1)
          (by simp at hL; omega) he
      have hcells' : ((Pre ++ A) ++ Y :: v :: B').flatten = (Pre ++ (A ++ [Y]) ++ v :: B').flatten := by
        simp
      rw [hcells'] at hw1
      obtain ⟨t, S, J', K', GO', GT', ht, hSp, hSs, ht1, hts⟩ :=
        ih (A ++ [Y]) v K (K + 8) 1 (Lang.tick (Lang.tick w 1) 1)
          (hA.append (Bytes.cons hY (fun _ h => by simp at h))) hB' hv
          (by simpa using hAB)
          (by
            intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hlt a ha
            · simp at ha; subst ha; exact hYv)
          (by simp; omega) rfl (by simp at hL ⊢; omega) ((hw1.tick 1).tick 1)
      refine ⟨t, S, J', K', GO', GT',
        Big.loop_eq_step hs.r5 hs.r6 rfl hbody ht, ?_, hSs, ht1, ?_⟩
      · refine hSp.trans ?_
        simp only [List.append_assoc, List.singleton_append]
        exact List.Perm.append_left A (List.Perm.swap v Y B')
      · simp at hts hws hcs ⊢; omega
    · -- stop here
      simp only [hYv, ite_false] at hc1
      obtain ⟨r, hr, hr1, hrs⟩ := go0_spec _ (hc1.tick 1)
      have hno : Big (Stmt.ite (.eq 7 6) swap (.op (.const 5 0))) c (Lang.tick r 1) :=
        Big.ite_eq_false hc1.r7 hc1.r6 (by omega) hr
      have he : Big (Stmt.block [compare, Stmt.ite (.eq 7 6) swap (.op (.const 5 0))])
          (Lang.tick (Lang.tick s 1) 1) (Lang.tick r 1) :=
        Big.block_cons hc (Big.block_cons hno (Big.skip _))
      have hbody : Big moveStep (Lang.tick s 1) (Lang.tick (Lang.tick r 1) 1) :=
        Big.ite_eq_false (by simpa using hs.r4) (by simpa using hs.r1)
          (by simp at hL; omega) he
      have hdone : Big moveRight (Lang.tick (Lang.tick (Lang.tick r 1) 1) 1)
          (Lang.tick (Lang.tick (Lang.tick (Lang.tick r 1) 1) 1) 2) :=
        Big.loop_eq_done (by simpa using hr1.status) (by simpa using hr1.r5)
          (by simpa using hr1.r6) (by omega)
      refine ⟨_, A ++ v :: Y :: B', J, K, 0, 0,
        Big.loop_eq_step hs.r5 hs.r6 rfl hbody hdone,
        List.Perm.refl _, sorted_insert_stop hAB hlt (by simpa using hYv), ?_, ?_⟩
      · have := ((((hr1.tick 1).tick 1).tick 1).tick 2)
        rwa [List.append_assoc] at this
      · simp at hrs hcs ⊢; omega

/-- The loop over the bytes to insert. -/
def outer : Stmt := Stmt.loop (.ne 2 13) insertNext

theorem outer_loop (x : List (List Bool)) (hx : Bytes x) :
    ∀ i (S : List (List Bool)) (s : State) (J K GO GT : Nat), i ≤ x.length →
      S.Perm (x.drop i) → Sorted S →
      Is (8 * x.length) (8 * i) J K GO GT (x.take i ++ S).flatten s →
      ∃ t S' J' K' GO' GT', Big outer s t ∧ S'.Perm x ∧ Sorted S' ∧
        Is (8 * x.length) 0 J' K' GO' GT' S'.flatten t ∧
        t.steps ≤ s.steps + i * (174 * x.length + 121) + 1 := by
  intro i
  induction i with
  | zero =>
    intro S s J K GO GT _ hp hS hs
    refine ⟨Lang.tick s 1, S, J, K, GO, GT, Big.loop_ne_done hs.status hs.r2 hs.r13 rfl,
      by simpa using hp, hS, by simpa using hs.tick 1, by simp⟩
  | succ i ih =>
    intro S s J K GO GT hi hp hS hs
    have hix : i < x.length := by omega
    have hlen : S.length = x.length - (i + 1) := by rw [hp.length_eq]; simp
    have hSb : Bytes S := Bytes.of_perm hp (fun b hb => hx b (List.mem_of_mem_drop hb))
    have hTb : Bytes (x.take i) := fun b hb => hx b (List.mem_of_mem_take hb)
    have hv : x[i].length = 8 := hx _ (List.getElem_mem hix)
    obtain ⟨u, hu, hu1, hus⟩ := start_outer (hs.tick 1)
    have hcells : (x.take (i + 1) ++ S).flatten = (x.take i ++ [] ++ x[i] :: S).flatten := by
      have htk : x.take (i + 1) = x.take i ++ [x[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hix]; rfl
      rw [htk]; simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [hcells, show 8 * (i + 1) - 8 = 8 * i by omega] at hu1
    obtain ⟨t, S', J', K', GO', GT', ht, hSp, hSs, ht1, hts⟩ :=
      inner_loop hTb S [] x[i] (8 * i) (8 * i + 8) GT u (fun _ h => by simp at h) hSb hv
        (by simpa using hS) (by simp) (by simp; omega) rfl (by simp; omega) hu1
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
    simp at hus hws hts
    have h174 : 174 * S.length ≤ 174 * x.length := Nat.mul_le_mul_left _ this
    rw [Nat.succ_mul]
    omega

theorem body_spec (x : List (List Bool)) (hx : Bytes x) :
    ∃ t S, Big reference.body (init x) t ∧ S.Perm x ∧ Sorted S ∧ t.regs 0 = .vec 0 ∧
      t.heap = [S.flatten] ∧ t.steps ≤ x.length * (174 * x.length + 121) + 4 := by
  have hlen := length_flatten_bytes hx
  obtain ⟨u, hu, hu1, hus⟩ : ∃ u, Big (Stmt.block [.op (.len 1 0), .op (.const 6 1),
      .op (.copy 2 1)]) (init x) u ∧
      Is (8 * x.length) (8 * x.length) 0 0 0 0 (x.take x.length ++ []).flatten u ∧
      u.steps = 3 := by
    simp only [List.take_length, List.append_nil]
    refine ⟨?t, ?big, ?is, ?st⟩
    case big =>
      repeat' first
        | exact Big.skip _
        | (apply Big.op
           simp [Op.instr, init, State.init, initRegs, exec, State.next, State.cells?, setReg])
        | apply Big.block_cons
    case is =>
      constructor <;> simp [*, init, State.init, initRegs, exec, State.next, State.cells?, setReg]
    case st => simp [init, State.init, initRegs, exec, State.next, State.cells?, setReg]
  obtain ⟨t, S, J, K, GO, GT, ht, hSp, hSs, ht1, hts⟩ :=
    outer_loop x hx x.length [] u 0 0 0 0 (Nat.le_refl _) (by simp) (by simp [Sorted]) hu1
  refine ⟨t, S, ?_, hSp, hSs, ht1.r0, ht1.heap, by omega⟩
  exact Big.block_append (l₁ := [_, _, _]) hu (Big.block_cons ht (Big.skip _))

/-- The reference program sorts every list of bytes in at most
`174 n² + 121 n + 5` steps. -/
theorem reference_spec (x : List (List Bool)) (hx : Bytes x) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 174 * x.length * x.length + 121 * x.length + 5 ∧
      Correct x (run reference.code f (init x)) := by
  rw [show reference.code = program reference.body from rfl]
  obtain ⟨t, S, ht, hSp, hSs, h0, hheap, hts⟩ := body_spec x hx
  obtain ⟨f, hf, hfs, hfr, hfh⟩ := program_run ht rfl rfl
  refine ⟨f, hf, ?_, 0, S, by rw [hfr, h0], by rw [hfh, hheap]; rfl, hSp, hSs⟩
  rw [hfs]
  have : x.length * (174 * x.length + 121) = 174 * x.length * x.length + 121 * x.length := by
    rw [Nat.mul_add, Nat.mul_comm x.length (174 * x.length), Nat.mul_comm x.length 121]
  omega

end BetterBound.Problems.SortBytes
