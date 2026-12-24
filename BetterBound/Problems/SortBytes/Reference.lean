import BetterBound.SchemeSyntax
import BetterBound.Problems.SortBytes.Lists

set_option linter.unusedSimpArgs false

/-!
# The reference program for `sort-bytes`

Insertion sort, written in Scheme. It inserts the bytes into the sorted end of
the list one at a time, from the last byte to the first. A byte moves right past
each smaller neighbour, by comparing the two bytes from the top bit down and
swapping their bits.

The proofs below name registers by number, in the order the program names its
variables: 0 `xs`, the vector; 1 `len`, its length in bits; 2 `next`, the start
of the next byte to insert; 3 `mover`, the start of the byte being moved; 4
`after`, the start of the byte after it; 5 `one`; 6 `bigger`; 7 `i` and 8 `j`,
positions; 9 `bit-a` and 10 `bit-b`, bits read; 11 `zero`, which is never set.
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

/-! ## The program -/

/-- The reference program: insertion sort, in place. -/
def reference : Scheme.Program := scheme! "
(define (sort-bytes xs)
  (define len (vector-length xs))
  (define next 0)
  (define mover 0)
  (define after 0)
  (define one 1)
  (define bigger 0)
  (define i 0)
  (define j 0)
  (define bit-a 0)
  (define bit-b 0)
  (define zero 0)
  ; bigger := 1 if the byte at mover is larger than the byte at after: compare
  ; the bits from the top down, and stop at the first bit where they differ
  (define (compare-loop)
    (if (not (= i mover))
        (begin
          (set! i (- i 1))
          (set! j (- j 1))
          (set! bit-a (vector-ref xs i))
          (set! bit-b (vector-ref xs j))
          (if (= bit-a bit-b)
              (compare-loop)
              (set! bigger bit-a)))))
  (define (compare)
    (set! i after)
    (set! j after)
    (set! j (+ j 8))
    (set! bigger 0)
    (compare-loop))
  ; exchange the bytes at mover and after, then move both one byte on
  (define (swap-loop)
    (if (not (= i after))
        (begin
          (set! bit-a (vector-ref xs i))
          (set! bit-b (vector-ref xs j))
          (vector-set! xs i bit-b)
          (vector-set! xs j bit-a)
          (set! i (+ i 1))
          (set! j (+ j 1))
          (swap-loop))))
  (define (swap)
    (set! i mover)
    (set! j after)
    (swap-loop)
    (set! mover after)
    (set! after (+ after 8)))
  ; move the byte right past each smaller neighbour
  (define (move-right)
    (if (not (= after len))
        (begin
          (compare)
          (if (= bigger one)
              (begin (swap) (move-right))))))
  ; insert the next byte, going from the end of the list towards its start
  (define (insert-next)
    (set! next (- next 8))
    (set! mover next)
    (set! after mover)
    (set! after (+ after 8))
    (move-right))
  (define (insert-all)
    (if (not (= next zero))
        (begin (insert-next) (insert-all))))
  (set! next len)
  (insert-all)
  xs)"
/-! ## What it translates to

The proofs reason about the statements that the program's procedures translate
to. `reference_main` checks that these are exactly what the program above
translates to. -/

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

/-- `move-right`. -/
def moveRight : Stmt := .fix (.ite (.ne 4 1)
  (Stmt.block [compare, .ite (.eq 6 5) (Stmt.block [swap, .again]) .skip]) .skip)

/-- `insert-next`. -/
def insertNext : Stmt := Stmt.block [Stmt.rep 8 (.op (.dec 2)), .op (.copy 3 2), .op (.copy 4 3),
  Stmt.rep 8 (.op (.inc 4)), moveRight]

/-- `insert-all`. -/
def outer : Stmt := .fix (.ite (.ne 2 11) (Stmt.block [insertNext, .again]) .skip)

/-- The program's eleven definitions. -/
def defs : List Stmt := [.op (.len 1 0), .op (.const 2 0), .op (.const 3 0), .op (.const 4 0),
  .op (.const 5 1), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 0), .op (.const 11 0)]

theorem reference_main : reference.main = Stmt.block (defs ++ [.op (.copy 2 1), outer]) := by
  decide +kernel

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

theorem Is.tick {L I J K GT : Nat} {cells : List Bool} {s : State}
    (h : Is L I J K GT cells s) (k : Nat) : Is L I J K GT cells (Lang.tick s k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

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

theorem start_outer {L I J K GT : Nat} {cells : List Bool} {s : State}
    (h : Is L I J K GT cells s) (hI : 8 ≤ I) :
    ∃ t, Big (Stmt.block [Stmt.rep 8 (.op (.dec 2)), .op (.copy 3 2), .op (.copy 4 3),
      Stmt.rep 8 (.op (.inc 4))]) s t ∧ Is L (I - 8) (I - 8) (I - 8 + 8) GT cells t ∧
      t.steps = s.steps + 18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, ⟨v9, h12⟩,
    ⟨v10, h13⟩, h14⟩ := h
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
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, ⟨v9, h12⟩, ⟨v10, h13⟩, h14⟩ := hs
    -- the four instructions before the test of the bits
    obtain ⟨u, hu, hu1, hu7, hu8, hu9, hu10, hus⟩ : ∃ u,
        Big (Stmt.block readBits) (Lang.tick s 1) u ∧
        Is L I J K 0 (P ++ X :: Y :: R).flatten u ∧
        u.regs 7 = .num (J + b) ∧ u.regs 8 = .num (K + b) ∧
        u.regs 9 = .num (if X[b] then 1 else 0) ∧ u.regs 10 = .num (if Y[b] then 1 else 0) ∧
        u.steps = s.steps + 5 := by
      refine ⟨?t, ?big, ?is, ?r7, ?r8, ?r9, ?r10, ?st⟩
      case big => simp only [readBits]; big_auto
      case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg, Lang.tick]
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
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := hu1
        constructor <;> simp_all [exec, State.next, State.cells?, setReg, Lang.tick, Op.instr]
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
      ⟨v10, h13⟩, h14⟩ := hs
    refine ⟨?t, ?big, ?is, ?r7, ?r8, ?st⟩
    case big => big_auto
    case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg]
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
    (s : State) (hs : Is L I J K GT cells₀ s)
    (hi : s.regs 7 = .num (J + k)) (hj : s.regs 8 = .num (K + k))
    (hrx : cells₀[J + k]? = some bx) (hry : cells₀[K + k]? = some by')
    (hl1 : J + k < cells₀.length) (hl2 : K + k < cells₁.length)
    (hw1 : cells₀.set (J + k) by' = cells₁) (hw2 : cells₁.set (K + k) bx = cells₂) :
    ∃ u, Big (Stmt.block swapBit) s u ∧ Is L I J K GT cells₂ u ∧
      u.regs 7 = .num (J + (k + 1)) ∧ u.regs 8 = .num (K + (k + 1)) ∧
      u.steps = s.steps + 6 := by
  have hrx' : cells₀[J + k] = bx := by
    rw [List.getElem?_eq_getElem hl1] at hrx; simpa using hrx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, ⟨v9, h12⟩, ⟨v10, h13⟩, h14⟩ := hs
  refine ⟨?t, ?big, ?is, ?r7, ?r8, ?st⟩
  case big => simp only [swapBit]; big_auto'
  case is =>
    constructor <;> simp [*, exec, State.next, State.cells?, setReg]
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
    obtain ⟨u, hu, hu1, hu7, hu8, hus⟩ := swap_step (Lang.tick s 1) (hs.tick 1)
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
    (hJ : J = 8 * P.length) (hK : K = J + 8) (s : State)
    (hs : Is L I J K GT (P ++ X :: Y :: R).flatten s) :
    ∃ t, Big swap s t ∧ Is L I K (K + 8) GT (P ++ Y :: X :: R).flatten t ∧
      t.steps = s.steps + 76 := by
  obtain ⟨u, hu, hu1, hu7, hu8, hus⟩ : ∃ u,
      Big (Stmt.block [.op (.copy 7 3), .op (.copy 8 4)]) s u ∧
      Is L I J K GT (P ++ mixed X Y 0 :: mixed Y X 0 :: R).flatten u ∧
      u.regs 7 = .num (J + 0) ∧ u.regs 8 = .num (K + 0) ∧ u.steps = s.steps + 2 := by
    rw [mixed_zero, mixed_zero]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, ⟨v9, h12⟩,
      ⟨v10, h13⟩, h14⟩ := hs
    refine ⟨?t, ?big, ?is, ?r7, ?r8, ?st⟩
    case big => big_auto
    case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg]
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  obtain ⟨v, hv, hv1, hvs⟩ := swap_loop hP hR hX hY hJ hK 8 0 rfl u hu1 hu7 hu8
  obtain ⟨w, hw, hw1, hws⟩ : ∃ w,
      Big (Stmt.block [.op (.copy 3 4), Stmt.rep 8 (.op (.inc 4))]) v w ∧
      Is L I K (K + 8) GT (P ++ Y :: X :: R).flatten w ∧ w.steps = v.steps + 9 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, ⟨v9, h12⟩,
      ⟨v10, h13⟩, h14⟩ := hv1
    refine ⟨?t2, ?big2, ?is2, ?st2⟩
    case big2 => big_auto
    case is2 => constructor <;> simp_all [exec, State.next, State.cells?, setReg] <;> omega
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  refine ⟨w, ?_, hw1, by omega⟩
  exact Big.block_append (l₁ := [_, _]) hu (Big.block_cons hv hw)

theorem inner_loop {L I : Nat} {Pre : List (List Bool)} (hPre : Bytes Pre) :
    ∀ (B A : List (List Bool)) (v : List Bool) (J K GT : Nat) (s : State),
      Bytes A → Bytes B → v.length = 8 →
      Sorted (A ++ B) → (∀ a ∈ A, ofBits a < ofBits v) →
      J = 8 * (Pre.length + A.length) → K = J + 8 →
      L = 8 * (Pre.length + A.length + 1 + B.length) →
      Is L I J K GT (Pre ++ A ++ v :: B).flatten s →
      ∃ t S J' K' GT', Big moveRight s t ∧ S.Perm (A ++ v :: B) ∧ Sorted S ∧
        Is L I J' K' GT' (Pre ++ S).flatten t ∧ t.steps ≤ s.steps + 155 * B.length + 80 := by
  intro B
  induction B with
  | nil =>
    intro A v J K GT s hA _ hv hAB hlt hJ hK hL hs
    refine ⟨_, A ++ v :: [], J, K, GT,
      Big.fix_done (Big.ite_ne_false hs.r4 hs.r1 (by simp at hL; omega) (Big.skip _)),
      List.Perm.refl _, sorted_insert_stop (by simpa using hAB) hlt (by simp), ?_, ?_⟩
    · simpa [List.append_assoc] using hs.tick 1
    · simp
  | cons Y B' ih =>
    intro A v J K GT s hA hB hv hAB hlt hJ hK hL hs
    have hY : Y.length = 8 := hB Y (by simp)
    have hB' : Bytes B' := fun b hb => hB b (by simp [hb])
    have hPA : Bytes (Pre ++ A) := hPre.append hA
    have hcells : (Pre ++ A ++ v :: Y :: B').flatten = ((Pre ++ A) ++ v :: Y :: B').flatten := by
      rw [List.append_assoc]
    rw [hcells] at hs
    have hKL : (K : Int) ≠ (L : Int) := by simp at hL; omega
    obtain ⟨c, hc, hc1, hcs⟩ := cmp_spec hPA hv hY (by simp; omega) hK _ (hs.tick 1)
    by_cases hYv : ofBits Y < ofBits v
    · -- swap and go on
      simp only [hYv, ite_true] at hc1
      obtain ⟨w, hw, hw1, hws⟩ := swap_spec hPA hB' hv hY (by simp; omega) hK _ (hc1.tick 1)
      have hsw : BigK (Stmt.ite (.eq 6 5) (Stmt.block [swap, .again]) .skip) c (Lang.tick w 1)
          true :=
        BigK.ite_eq_true hc1.r6 hc1.r5 rfl (BigK.block_snoc (l := [swap]) hw
          (BigK.again _ hw1.status))
      have hbody : BigK (Stmt.ite (.ne 4 1) (Stmt.block [compare,
          .ite (.eq 6 5) (Stmt.block [swap, .again]) .skip]) .skip) s (Lang.tick w 1) true :=
        BigK.ite_ne_true hs.r4 hs.r1 hKL (BigK.block_snoc (l := [compare]) hc hsw)
      have hcells' : ((Pre ++ A) ++ Y :: v :: B').flatten = (Pre ++ (A ++ [Y]) ++ v :: B').flatten := by
        simp
      rw [hcells'] at hw1
      obtain ⟨t, S, J', K', GT', ht, hSp, hSs, ht1, hts⟩ :=
        ih (A ++ [Y]) v K (K + 8) 1 (Lang.tick w 1)
          (hA.append (Bytes.cons hY (fun _ h => by simp at h))) hB' hv
          (by simpa using hAB)
          (by
            intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hlt a ha
            · simp at ha; subst ha; exact hYv)
          (by simp; omega) rfl (by simp at hL ⊢; omega) (hw1.tick 1)
      refine ⟨t, S, J', K', GT', Big.fix_again hbody ht, ?_, hSs, ht1, ?_⟩
      · refine hSp.trans ?_
        simp only [List.append_assoc, List.singleton_append]
        exact List.Perm.append_left A (List.Perm.swap v Y B')
      · simp at hts hws hcs ⊢; omega
    · -- stop here
      simp only [hYv, ite_false] at hc1
      have hno := BigK.ite_eq_false (t := Stmt.block [swap, .again]) hc1.r6 hc1.r5
        (by simp) (Big.skip (Lang.tick c 1))
      have hbody := BigK.ite_ne_true (e := Stmt.skip) hs.r4 hs.r1 hKL
        (BigK.block_snoc (l := [compare]) hc hno)
      refine ⟨_, A ++ v :: Y :: B', J, K, 0, Big.fix_done hbody,
        List.Perm.refl _, sorted_insert_stop hAB hlt (by simpa using hYv), ?_, ?_⟩
      · have := ((hc1.tick 1).tick 1).tick 1
        simpa [List.append_assoc] using this
      · simp at hcs ⊢; omega

theorem outer_loop (x : List (List Bool)) (hx : Bytes x) :
    ∀ i (S : List (List Bool)) (s : State) (J K GT : Nat), i ≤ x.length →
      S.Perm (x.drop i) → Sorted S →
      Is (8 * x.length) (8 * i) J K GT (x.take i ++ S).flatten s →
      ∃ t S' J' K' GT', Big outer s t ∧ S'.Perm x ∧ Sorted S' ∧
        Is (8 * x.length) 0 J' K' GT' S'.flatten t ∧
        t.steps ≤ s.steps + i * (155 * x.length + 100) + 1 := by
  intro i
  induction i with
  | zero =>
    intro S s J K GT _ hp hS hs
    refine ⟨Lang.tick s 1, S, J, K, GT,
      Big.fix_done (Big.ite_ne_false hs.r2 hs.r11 rfl (Big.skip _)),
      by simpa using hp, hS, by simpa using hs.tick 1, by simp⟩
  | succ i ih =>
    intro S s J K GT hi hp hS hs
    have hix : i < x.length := by omega
    have hlen : S.length = x.length - (i + 1) := by rw [hp.length_eq]; simp
    have hSb : Bytes S := Bytes.of_perm hp (fun b hb => hx b (List.mem_of_mem_drop hb))
    have hTb : Bytes (x.take i) := fun b hb => hx b (List.mem_of_mem_take hb)
    have hv : x[i].length = 8 := hx _ (List.getElem_mem hix)
    obtain ⟨u, hu, hu1, hus⟩ := start_outer (hs.tick 1) (by omega)
    have hcells : (x.take (i + 1) ++ S).flatten = (x.take i ++ [] ++ x[i] :: S).flatten := by
      have htk : x.take (i + 1) = x.take i ++ [x[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hix]; rfl
      rw [htk]; simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [hcells, show 8 * (i + 1) - 8 = 8 * i by omega] at hu1
    obtain ⟨t, S', J', K', GT', ht, hSp, hSs, ht1, hts⟩ :=
      inner_loop hTb S [] x[i] (8 * i) (8 * i + 8) GT u (fun _ h => by simp at h) hSb hv
        (by simpa using hS) (by simp) (by simp; omega) rfl (by simp; omega) hu1
    have hp' : S'.Perm (x.drop i) := by
      rw [List.drop_eq_getElem_cons hix]
      exact hSp.trans (List.Perm.cons _ hp)
    obtain ⟨w, S'', J'', K'', GT'', hw, hSp', hSs', hw1, hws⟩ :=
      ih S' (Lang.tick t 1) J' K' GT' (by omega) hp' hSs (ht1.tick 1)
    have hins : Big insertNext (Lang.tick s 1) t :=
      Big.block_append hu (Big.block_cons ht (Big.skip _))
    have hbody : BigK (Stmt.ite (.ne 2 11) (Stmt.block [insertNext, .again]) .skip) s
        (Lang.tick t 1) true :=
      BigK.ite_ne_true hs.r2 hs.r11 (by omega)
        (BigK.block_snoc (l := [insertNext]) hins (BigK.again _ ht1.status))
    refine ⟨w, S'', J'', K'', GT'', Big.fix_again hbody hw, hSp', hSs', hw1, ?_⟩
    have : S.length ≤ x.length := by omega
    simp at hus hws hts
    have h155 : 155 * S.length ≤ 155 * x.length := Nat.mul_le_mul_left _ this
    rw [Nat.succ_mul]
    omega

theorem body_spec (x : List (List Bool)) (hx : Bytes x) :
    ∃ t S, Big reference.main (init x) t ∧ S.Perm x ∧ Sorted S ∧ t.regs 0 = .vec 0 ∧
      t.heap = [S.flatten] ∧ t.steps ≤ x.length * (155 * x.length + 100) + 13 := by
  have hlen := length_flatten_bytes hx
  obtain ⟨u, hu, hu1, hus⟩ : ∃ u, Big (Stmt.block (defs ++ [.op (.copy 2 1)])) (init x) u ∧
      Is (8 * x.length) (8 * x.length) 0 0 0 (x.take x.length ++ []).flatten u ∧
      u.steps = 12 := by
    simp only [List.take_length, List.append_nil, defs, List.cons_append, List.nil_append]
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
  obtain ⟨t, S, J, K, GT, ht, hSp, hSs, ht1, hts⟩ :=
    outer_loop x hx x.length [] u 0 0 0 (Nat.le_refl _) (by simp) (by simp [Sorted]) hu1
  refine ⟨t, S, ?_, hSp, hSs, ht1.r0, ht1.heap, by omega⟩
  rw [reference_main, show defs ++ [.op (.copy 2 1), outer] = (defs ++ [.op (.copy 2 1)]) ++ [outer]
    by simp]
  exact Big.block_append hu (Big.block_cons ht (Big.skip _))

/-- The reference program sorts every list of bytes in at most
`155 n² + 100 n + 14` steps. -/
theorem reference_spec (x : List (List Bool)) (hx : Bytes x) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 155 * x.length * x.length + 100 * x.length + 14 ∧
      Correct x (run reference.code f (init x)) := by
  obtain ⟨t, S, ht, hSp, hSs, h0, hheap, hts⟩ := body_spec x hx
  obtain ⟨f, hf, hfs, hfr, hfh⟩ := Program.run ht rfl rfl
  refine ⟨f, hf, ?_, 0, S, by rw [hfr, h0], by rw [hfh, hheap]; rfl, hSp, hSs⟩
  rw [hfs]
  have : x.length * (155 * x.length + 100) = 155 * x.length * x.length + 100 * x.length := by
    rw [Nat.mul_add, Nat.mul_comm x.length (155 * x.length), Nat.mul_comm x.length 100]
  omega

end BetterBound.Problems.SortBytes
