import BetterBound.Problems.SortBytes

/-! Radix sort, one bit at a time.

The program sorts the bytes by their lowest bit, then by the next one, and so on
for all eight bits. Each pass copies the bytes whose next bit is 0, then those
whose next bit is 1, into a second vector, keeping their order, and turns each
byte by one bit as it copies it, so the bit to sort by next is always the
byte's first. Then the two vectors swap roles. After eight passes, an even
number, the sorted bytes are back in the input vector, which the program
returns.

Every run on n bytes takes exactly 400 n + 103 steps (`program_spec`): 16 n for
the second vector, 48 n + 11 for each of the eight passes, and 103 for the
rest. Lists have 1,000 bytes on average, so the score is 400,103. -/

open BetterBound BetterBound.Lang BetterBound.Problems.SortBytes

set_option maxRecDepth 20000

namespace BetterBoundSubmission

def program : Scheme.Program := scheme! "
(define (sort-bytes xs)
  (define len (vector-length xs))
  (define src xs)
  (define dst 0)
  (define spare 0)
  (define i 0)
  (define j 0)
  (define first 0)
  (define bit 0)
  (define round 0)
  (define eight 8)
  (define zero 0)
  (define one 1)
  (define (move-bit)
    (set! i (+ i 1))
    (set! bit (vector-ref src i))
    (vector-set! dst j bit)
    (set! j (+ j 1)))
  (define (copy-rotated)
    (move-bit)
    (move-bit)
    (move-bit)
    (move-bit)
    (move-bit)
    (move-bit)
    (move-bit)
    (vector-set! dst j first)
    (set! j (+ j 1))
    (set! i (+ i 1)))
  (define (zeros)
    (if (not (= i len))
        (begin
          (set! first (vector-ref src i))
          (if (= first zero)
              (copy-rotated)
              (set! i (+ i 8)))
          (zeros))))
  (define (ones)
    (if (not (= i len))
        (begin
          (set! first (vector-ref src i))
          (if (= first one)
              (copy-rotated)
              (set! i (+ i 8)))
          (ones))))
  (define (pass)
    (set! i 0)
    (set! j 0)
    (zeros)
    (set! i 0)
    (ones)
    (set! spare src)
    (set! src dst)
    (set! dst spare))
  (define (passes)
    (if (not (= round eight))
        (begin
          (pass)
          (set! round (+ round 1))
          (passes))))
  (set! dst (make-vector len 0))
  (passes)
  xs)"
#eval program.valid
#eval program.code.length
#eval repr program.code

def moveBit : Stmt := Stmt.block [.op (.inc 5), .op (.read 8 2 5), .op (.write 3 6 8), .op (.inc 6)]
def copyRot : Stmt := Stmt.block [moveBit, moveBit, moveBit, moveBit, moveBit, moveBit, moveBit,
  .op (.write 3 6 7), .op (.inc 6), .op (.inc 5)]
def scan (r : Reg) : Stmt := .fix (.ite (.ne 5 1)
  (Stmt.block [.op (.read 7 2 5), .ite (.eq 7 r) copyRot (Stmt.rep 8 (.op (.inc 5))), .again]) .skip)
def pass : Stmt := Stmt.block [.op (.const 5 0), .op (.const 6 0), scan 11, .op (.const 5 0), scan 12,
  .op (.copy 4 2), .op (.copy 2 3), .op (.copy 3 4)]
def passes : Stmt := .fix (.ite (.ne 9 10)
  (Stmt.block [pass, .op (.inc 9), .again]) .skip)
def vars : List Stmt := [.op (.len 1 0), .op (.copy 2 0), .op (.const 3 0), .op (.const 4 0),
  .op (.const 5 0), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 8), .op (.const 11 0), .op (.const 12 1)]
theorem main_eq : program.main = Stmt.block (vars ++ [.op (.mkvec 3 1), passes]) := by
  decide +kernel

/-! ## Radix sort on lists of bytes -/

/-- A byte with its first bit moved to the end. -/
def rot (b : List Bool) : List Bool := b.drop 1 ++ b.take 1

/-- `rot` done `k` times. -/
def rotN : Nat → List Bool → List Bool
  | 0, b => b
  | k + 1, b => rot (rotN k b)

theorem byte_eq {b : List Bool} (h : b.length = 8) :
    ∃ q0 q1 q2 q3 q4 q5 q6 q7 : Bool, b = [q0, q1, q2, q3, q4, q5, q6, q7] := by
  match b, h with
  | [q0, q1, q2, q3, q4, q5, q6, q7], _ => exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩

theorem length_rot {b : List Bool} (h : b.length = 8) : (rot b).length = 8 := by
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := byte_eq h
  rfl

theorem length_rotN {b : List Bool} (h : b.length = 8) : ∀ k, (rotN k b).length = 8
  | 0 => h
  | k + 1 => length_rot (length_rotN h k)

theorem first_rotN {b : List Bool} (h : b.length = 8) {k : Nat} (hk : k < 8) :
    (rotN k b).getD 0 false = b.getD k false := by
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := byte_eq h
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

theorem rotN_eight {b : List Bool} (h : b.length = 8) : rotN 8 b = b := by
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := byte_eq h
  rfl

/-- The value of the lowest `k` bits. -/
def low (k : Nat) (b : List Bool) : Nat := ofBits (b.take k)

theorem ofBits_lt_two_pow : ∀ l : List Bool, ofBits l < 2 ^ l.length
  | [] => by simp [ofBits]
  | x :: xs => by
    have := ofBits_lt_two_pow xs
    simp only [ofBits, List.length_cons, Nat.pow_succ]
    cases x <;> simp <;> omega

theorem low_lt (k : Nat) (b : List Bool) : low k b < 2 ^ k := by
  have h1 := ofBits_lt_two_pow (b.take k)
  have h2 : (b.take k).length ≤ k := by simp [Nat.min_le_left]
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

theorem low_succ : ∀ (b : List Bool) (k : Nat), k < b.length →
    low (k + 1) b = low k b + 2 ^ k * (if b.getD k false then 1 else 0)
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by simp [low, ofBits]
  | x :: xs, k + 1, h => by
    have ih := low_succ xs k (by simp at h; omega)
    simp only [low] at ih ⊢
    simp only [List.take_succ_cons, ofBits, ih, List.getD_cons_succ, Nat.pow_succ]
    cases xs.getD k false <;> simp <;> omega

theorem low_eight {b : List Bool} (h : b.length = 8) : low 8 b = ofBits b := by
  simp [low, List.take_of_length_le (Nat.le_of_eq h)]

/-- One round of radix sort: the bytes whose bit `k` is 0, in order, then those
whose bit `k` is 1, in order. -/
def part (k : Nat) (U : List (List Bool)) : List (List Bool) :=
  U.filter (fun b => !b.getD k false) ++ U.filter (fun b => b.getD k false)

theorem part_perm (k : Nat) (U : List (List Bool)) : (part k U).Perm U := by
  have h := List.filter_append_perm (fun b : List Bool => !b.getD k false) U
  simpa [part] using h

/-- The bytes are in order of their lowest `k` bits. -/
def LowSorted (k : Nat) (U : List (List Bool)) : Prop := U.Pairwise (fun a c => low k a ≤ low k c)

theorem lowSorted_part {k : Nat} {U : List (List Bool)} (hU : Bytes U) (hk : k < 8)
    (hs : LowSorted k U) : LowSorted (k + 1) (part k U) := by
  unfold LowSorted part at *
  have hlow : ∀ b ∈ U, low (k + 1) b = low k b + 2 ^ k * (if b.getD k false then 1 else 0) :=
    fun b hb => low_succ b k (by rw [hU b hb]; exact hk)
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine (hs.filter _).imp_of_mem ?_
    intro a c ha hc h
    have ha' := List.mem_filter.mp ha
    have hc' := List.mem_filter.mp hc
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at ha' hc'
    rw [hlow a ha'.1, hlow c hc'.1, ha'.2, hc'.2]
    simpa using h
  · refine (hs.filter _).imp_of_mem ?_
    intro a c ha hc h
    have ha' := List.mem_filter.mp ha
    have hc' := List.mem_filter.mp hc
    rw [hlow a ha'.1, hlow c hc'.1, ha'.2, hc'.2]
    simpa using h
  · intro a ha c hc
    have ha' := List.mem_filter.mp ha
    have hc' := List.mem_filter.mp hc
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at ha'
    rw [hlow a ha'.1, hlow c hc'.1, ha'.2, hc'.2]
    have := low_lt k a
    simp
    omega

/-- Radix sort's first `k` rounds. -/
def radix : Nat → List (List Bool) → List (List Bool)
  | 0, U => U
  | k + 1, U => part k (radix k U)

theorem radix_perm : ∀ (k : Nat) (U : List (List Bool)), (radix k U).Perm U
  | 0, _ => List.Perm.refl _
  | k + 1, U => (part_perm k _).trans (radix_perm k U)

theorem radix_bytes {U : List (List Bool)} (hU : Bytes U) (k : Nat) : Bytes (radix k U) :=
  Bytes.of_perm (radix_perm k U) hU

theorem radix_lowSorted {U : List (List Bool)} (hU : Bytes U) :
    ∀ k, k ≤ 8 → LowSorted k (radix k U)
  | 0, _ => by
    unfold LowSorted
    exact List.pairwise_of_forall (fun _ _ => Nat.le_refl _)
  | k + 1, hk => lowSorted_part (radix_bytes hU k) (by omega) (radix_lowSorted hU k (by omega))

theorem radix_sorted {U : List (List Bool)} (hU : Bytes U) : Sorted (radix 8 U) := by
  have h := radix_lowSorted hU 8 (Nat.le_refl _)
  unfold LowSorted at h
  unfold Sorted
  refine h.imp_of_mem ?_
  intro a c ha hc hac
  rwa [low_eight (radix_bytes hU 8 a ha), low_eight (radix_bytes hU 8 c hc)] at hac

/-! ## What one pass of the program does to the stored bytes

The program keeps each byte turned by `rotN k` after `k` passes, so the bit it
sorts by next is always the byte's first. -/

/-- The bytes whose first bit is `c`, each turned by one more bit. -/
def keep (c : Bool) (S : List (List Bool)) : List (List Bool) :=
  (S.filter (fun s => s.getD 0 false == c)).map rot

/-- One pass: the bytes starting with 0, then those starting with 1. -/
def passS (S : List (List Bool)) : List (List Bool) := keep false S ++ keep true S

theorem passS_rotN {U : List (List Bool)} (hU : Bytes U) {k : Nat} (hk : k < 8) :
    passS (U.map (rotN k)) = (part k U).map (rotN (k + 1)) := by
  have hf : ∀ (c : Bool), (U.map (rotN k)).filter (fun s => s.getD 0 false == c) =
      (U.filter (fun b => b.getD k false == c)).map (rotN k) := by
    intro c
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro b hb
    have h := first_rotN (hU b hb) hk
    simp only [Function.comp, h]
  simp only [passS, keep, part, hf, List.map_append, List.map_map]
  congr 2
  · congr 1
    funext b
    cases b.getD k false <;> rfl
  · congr 1
    funext b
    cases b.getD k false <;> rfl

/-- `k` passes. -/
def passesS : Nat → List (List Bool) → List (List Bool)
  | 0, S => S
  | k + 1, S => passS (passesS k S)

theorem passesS_eq {U : List (List Bool)} (hU : Bytes U) :
    ∀ k, k ≤ 8 → passesS k U = (radix k U).map (rotN k)
  | 0, _ => by simp [passesS, radix, rotN]
  | k + 1, hk => by
    rw [passesS, passesS_eq hU k (by omega), passS_rotN (radix_bytes hU k) (by omega)]
    rfl

theorem passesS_eight {U : List (List Bool)} (hU : Bytes U) : passesS 8 U = radix 8 U := by
  rw [passesS_eq hU 8 (Nat.le_refl _)]
  conv => rhs; rw [← List.map_id (radix 8 U)]
  apply List.map_congr_left
  intro b hb
  exact rotN_eight (radix_bytes hU 8 b hb)

attribute [-simp] Int.natCast_add Int.natCast_mul
attribute [-simp] Nat.cast_ite
attribute [local simp] Int.natCast_nonneg
  BetterBound.Problems.SortBytes.pull_add BetterBound.Problems.SortBytes.pull_add_one
  BetterBound.Problems.SortBytes.pull_add_eight BetterBound.Problems.SortBytes.pull_mul
  BetterBound.Problems.SortBytes.pull_eight_mul BetterBound.Problems.SortBytes.pull_sub_one
  BetterBound.Problems.SortBytes.natCast_eq_one

/-- The two vectors: the one being read (`S`) at position `a`, and the one being
written (`D`) at the other position. -/
def hp (a : Nat) (S D : List Bool) : List (List Bool) := if a = 0 then [S, D] else [D, S]

@[simp] theorem hp_src {a : Nat} {S D : List Bool} (ha : a ≤ 1) : (hp a S D)[a]? = some S := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> rfl

@[simp] theorem hp_dst {a : Nat} {S D : List Bool} (ha : a ≤ 1) :
    (hp a S D)[1 - a]? = some D := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> rfl

@[simp] theorem hp_set {a : Nat} {S D D' : List Bool} (ha : a ≤ 1) :
    (hp a S D).set (1 - a) D' = hp a S D' := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> rfl

/-- What the program keeps in its registers while it sorts. Register 4 (`spare`)
can hold anything. -/
structure St (L a : Nat) (S D : List Bool) (I J R : Nat) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = hp a S D
  ha : a ≤ 1
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num L
  r2 : s.regs 2 = .vec a
  r3 : s.regs 3 = .vec (1 - a)
  r5 : s.regs 5 = .num I
  r6 : s.regs 6 = .num J
  r7 : ∃ v, s.regs 7 = .num v
  r8 : ∃ v, s.regs 8 = .num v
  r9 : s.regs 9 = .num R
  r10 : s.regs 10 = .num 8
  r11 : s.regs 11 = .num 0
  r12 : s.regs 12 = .num 1

theorem St.tick {L a I J R : Nat} {S D : List Bool} {s : State} (h : St L a S D I J R s) (k : Nat) :
    St L a S D I J R (Lang.tick s k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem move_spec {L a I J R : Nat} {S D : List Bool} {b : Bool} (s : State)
    (hs : St L a S D I J R s) (hb : S[I + 1]? = some b) (hJ : J < D.length) :
    ∃ t, Big moveBit s t ∧ St L a S (D.set J b) (I + 1) (J + 1) R t ∧ t.regs 7 = s.regs 7 ∧
      t.steps = s.steps + 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, h12, h13, h14, h15⟩ := hs
  refine ⟨?t, ?big, ?st, ?r7, ?steps⟩
  case big => simp only [moveBit]; big_auto'
  case st => constructor <;> simp [*, exec, State.next, State.cells?, setReg]
  all_goals simp [*, exec, State.next, State.cells?, setReg]

theorem get_mid (A L : List Bool) (k : Nat) : (A ++ L)[A.length + k]? = L[k]? := by
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

theorem set_mid0 (A L : List Bool) (c : Bool) : (A ++ L).set A.length c = A ++ L.set 0 c := by
  rw [List.set_append_right _ _ (by omega)]
  simp

theorem set_mid (A L : List Bool) (k : Nat) (c : Bool) :
    (A ++ L).set (A.length + k) c = A ++ L.set k c := by
  rw [List.set_append_right _ _ (by omega)]
  congr 2
  omega

/-- Copy the byte `q0 … q7` from position `A.length` of the vector being read to
position `W.length` of the other, as `q1 … q7 q0`. -/
theorem copy_spec {L a R : Nat} {A C W E : List Bool} {q0 q1 q2 q3 q4 q5 q6 q7 : Bool}
    {d0 d1 d2 d3 d4 d5 d6 d7 : Bool} (s : State)
    (hs : St L a (A ++ [q0, q1, q2, q3, q4, q5, q6, q7] ++ C)
      (W ++ [d0, d1, d2, d3, d4, d5, d6, d7] ++ E) A.length W.length R s)
    (h7 : s.regs 7 = .num (if q0 then 1 else 0)) :
    ∃ t, Big copyRot s t ∧ St L a (A ++ [q0, q1, q2, q3, q4, q5, q6, q7] ++ C)
      (W ++ [q1, q2, q3, q4, q5, q6, q7, q0] ++ E) (A.length + 8) (W.length + 8) R t ∧
      t.steps = s.steps + 31 := by
  have g : ∀ k, (A ++ [q0, q1, q2, q3, q4, q5, q6, q7] ++ C)[A.length + k]? =
      ([q0, q1, q2, q3, q4, q5, q6, q7] ++ C)[k]? := fun k => by
    rw [List.append_assoc, get_mid]
  have hD : (W ++ [d0, d1, d2, d3, d4, d5, d6, d7] ++ E).length = W.length + 8 + E.length := by
    simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  obtain ⟨u1, hu1, hs1, h71, hn1⟩ := move_spec s hs (b := q1) (by rw [g 1]; rfl) (by omega)
  obtain ⟨u2, hu2, hs2, h72, hn2⟩ := move_spec u1 hs1 (b := q2)
    (by rw [Nat.add_assoc, g]; rfl) (by simp <;> omega)
  obtain ⟨u3, hu3, hs3, h73, hn3⟩ := move_spec u2 hs2 (b := q3)
    (by rw [Nat.add_assoc, Nat.add_assoc, g]; rfl) (by simp <;> omega)
  obtain ⟨u4, hu4, hs4, h74, hn4⟩ := move_spec u3 hs3 (b := q4)
    (by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, g]; rfl) (by simp <;> omega)
  obtain ⟨u5, hu5, hs5, h75, hn5⟩ := move_spec u4 hs4 (b := q5)
    (by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, g]; rfl) (by simp <;> omega)
  obtain ⟨u6, hu6, hs6, h76, hn6⟩ := move_spec u5 hs5 (b := q6)
    (by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, g]; rfl)
    (by simp <;> omega)
  obtain ⟨u7, hu7, hs7, h77, hn7⟩ := move_spec u6 hs6 (b := q7)
    (by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
      Nat.add_assoc, g]; rfl)
    (by simp <;> omega)
  have hfill : ((((((((W ++ [d0, d1, d2, d3, d4, d5, d6, d7] ++ E).set W.length q1).set
      (W.length + 1) q2).set (W.length + 1 + 1) q3).set (W.length + 1 + 1 + 1) q4).set
      (W.length + 1 + 1 + 1 + 1) q5).set (W.length + 1 + 1 + 1 + 1 + 1) q6).set
      (W.length + 1 + 1 + 1 + 1 + 1 + 1) q7).set (W.length + 1 + 1 + 1 + 1 + 1 + 1 + 1) q0 =
      W ++ [q1, q2, q3, q4, q5, q6, q7, q0] ++ E := by
    simp [List.append_assoc, Nat.add_assoc, set_mid, set_mid0]
  have h7' : u7.regs 7 = .num (if q0 then 1 else 0) := by
    rw [h77, h76, h75, h74, h73, h72, h71, h7]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -, ⟨v8, g11⟩, g12, g13, g14, g15⟩ := hs7
  refine ⟨?t, ?big, ?st, ?steps⟩
  case big =>
    have hlt : W.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 <
        W.length + (E.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by omega
    simp only [copyRot]
    refine Big.block_cons hu1 (Big.block_cons hu2 (Big.block_cons hu3 (Big.block_cons hu4
      (Big.block_cons hu5 (Big.block_cons hu6 (Big.block_cons hu7 ?_))))))
    big_auto'
  case st =>
    rw [← hfill]
    have hlt : W.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 <
        W.length + (E.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by omega
    constructor <;> simp [*, exec, State.next, State.cells?, setReg]
  all_goals
    have hlt : W.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 <
        W.length + (E.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by omega
    simp [*, exec, State.next, State.cells?, setReg] <;> omega

theorem skip_spec {L a I J R : Nat} {S D : List Bool} (s : State) (hs : St L a S D I J R s) :
    ∃ t, Big (Stmt.rep 8 (.op (.inc 5))) s t ∧ St L a S D (I + 8) J R t ∧
      t.steps = s.steps + 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, h12, h13, h14, h15⟩ := hs
  refine ⟨?t, ?big, ?st, ?steps⟩
  case big => big_auto
  case st => constructor <;> simp_all [exec, State.next, State.cells?, setReg] <;> omega
  case steps => simp_all [exec, State.next, State.cells?, setReg]

theorem read_spec {L a I J R : Nat} {S D : List Bool} {b : Bool} (s : State)
    (hs : St L a S D I J R s) (hb : S[I]? = some b) :
    ∃ t, Big (.op (.read 7 2 5)) s t ∧ St L a S D I J R t ∧
      t.regs 7 = .num (if b then 1 else 0) ∧ t.steps = s.steps + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, h12, h13, h14, h15⟩ := hs
  refine ⟨exec (Op.read 7 2 5).instr s, Big.op _ _ ?_, ?_, ?_, ?_⟩
  · simp [*, exec, State.next, State.cells?, setReg]
  · constructor <;> simp [*, exec, State.next, State.cells?, setReg]
  all_goals simp [*, exec, State.next, State.cells?, setReg]

/-- The scan that copies, in order, every byte whose first bit is `c`. Register
`r` holds `c` as a number. -/
theorem scan_spec {L a R : Nat} {r : Reg} {c : Bool}
    (hrc : (r = 11 ∧ c = false) ∨ (r = 12 ∧ c = true)) :
    ∀ (Q P W Rb : List (List Bool)) (s : State), Bytes P → Bytes Q → Bytes W → Bytes Rb →
      L = 8 * (P ++ Q).length → (keep c Q).length ≤ Rb.length →
      St L a (P ++ Q).flatten (W ++ Rb).flatten (8 * P.length) (8 * W.length) R s →
      ∃ t, Big (scan r) s t ∧
        St L a (P ++ Q).flatten (W ++ keep c Q ++ Rb.drop (keep c Q).length).flatten L
          (8 * (W ++ keep c Q).length) R t ∧
        t.steps = s.steps + 13 * Q.length + 22 * (keep c Q).length + 1 := by
  have hreg : ∀ {L a I J R : Nat} {S D : List Bool} {s : State}, St L a S D I J R s →
      s.regs r = .num (if c then 1 else 0) := by
    intro L a I J R S D s hs
    rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hs.r11
    · simpa using hs.r12
  intro Q
  induction Q with
  | nil =>
    intro P W Rb s _ _ _ _ hL _ hs
    refine ⟨Lang.tick s 1, Big.fix_done (Big.ite_ne_false hs.r5 hs.r1 (by simp [hL]) (Big.skip _)),
      ?_, by simp [keep]⟩
    have := hs.tick 1
    simp only [List.append_nil] at hL this
    simpa [keep, hL] using this
  | cons q Q ih =>
    intro P W Rb s hP hQ hW hRb hL hk hs
    have hq : q.length = 8 := hQ q (by simp)
    have hQ' : Bytes Q := fun b hb => hQ b (by simp [hb])
    have hPq : Bytes (P ++ [q]) := hP.append (Bytes.cons hq (fun _ h => by simp at h))
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := byte_eq hq
    have hsrc : (P ++ [q0, q1, q2, q3, q4, q5, q6, q7] :: Q).flatten =
        P.flatten ++ [q0, q1, q2, q3, q4, q5, q6, q7] ++ Q.flatten := by simp
    have hlenP := length_flatten_bytes hP
    have hne : ((8 * P.length : Nat) : Int) ≠ (L : Int) := by
      simp [List.length_append] at hL; omega
    -- read the first bit
    have hb0 : (P ++ [q0, q1, q2, q3, q4, q5, q6, q7] :: Q).flatten[8 * P.length]? = some q0 := by
      rw [hsrc, ← hlenP, List.append_assoc]
      simpa using get_mid P.flatten ([q0, q1, q2, q3, q4, q5, q6, q7] ++ Q.flatten) 0
    obtain ⟨u, hu, hus, hu7, hun⟩ := read_spec (Lang.tick s 1) (hs.tick 1) hb0
    have hr := hreg hus
    by_cases hc : q0 = c
    · -- copy the byte
      subst hc
      have hkeep : keep q0 ([q0, q1, q2, q3, q4, q5, q6, q7] :: Q) =
          [q1, q2, q3, q4, q5, q6, q7, q0] :: keep q0 Q := by
        simp [keep, List.filter_cons, rot]
      rw [hkeep] at hk ⊢
      obtain ⟨X, Rb', rfl⟩ : ∃ X Rb', Rb = X :: Rb' := by
        cases Rb with
        | nil => simp at hk
        | cons X Rb' => exact ⟨X, Rb', rfl⟩
      have hX : X.length = 8 := hRb X (by simp)
      have hRb' : Bytes Rb' := fun b hb => hRb b (by simp [hb])
      obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := byte_eq hX
      have hdst : (W ++ [d0, d1, d2, d3, d4, d5, d6, d7] :: Rb').flatten =
          W.flatten ++ [d0, d1, d2, d3, d4, d5, d6, d7] ++ Rb'.flatten := by simp
      have hlenW := length_flatten_bytes hW
      have hus' := hus
      rw [hsrc, hdst, ← hlenP, ← hlenW] at hus'
      obtain ⟨v, hv, hvs, hvn⟩ := copy_spec (Lang.tick u 1) (hus'.tick 1) (by simpa using hu7)
      have hite : Big (Stmt.ite (.eq 7 r) copyRot (Stmt.rep 8 (.op (.inc 5)))) u v :=
        Big.ite_eq_true hu7 hr (by cases q0 <;> rfl) hv
      have hWq : Bytes (W ++ [[q1, q2, q3, q4, q5, q6, q7, q0]]) :=
        hW.append (Bytes.cons rfl (fun _ h => by simp at h))
      have hvs' : St L a (P ++ [q0, q1, q2, q3, q4, q5, q6, q7] :: Q).flatten
          (W ++ [[q1, q2, q3, q4, q5, q6, q7, q0]] ++ Rb').flatten
          (8 * (P ++ [[q0, q1, q2, q3, q4, q5, q6, q7]]).length)
          (8 * (W ++ [[q1, q2, q3, q4, q5, q6, q7, q0]]).length) R v := by
        have e1 : (W ++ [[q1, q2, q3, q4, q5, q6, q7, q0]] ++ Rb').flatten =
            W.flatten ++ [q1, q2, q3, q4, q5, q6, q7, q0] ++ Rb'.flatten := by simp
        rw [hsrc, e1]
        simp only [List.length_append, List.length_singleton]
        rw [show 8 * (P.length + 1) = P.flatten.length + 8 by omega,
          show 8 * (W.length + 1) = W.flatten.length + 8 by omega]
        exact hvs
      have hbody : BigK (Stmt.ite (.ne 5 1) (Stmt.block [.op (.read 7 2 5),
          .ite (.eq 7 r) copyRot (Stmt.rep 8 (.op (.inc 5))), .again]) .skip) s
          (Lang.tick v 1) true :=
        BigK.ite_ne_true hs.r5 hs.r1 hne
          (BigK.block_snoc (l := [_, _]) (Big.block_cons hu hite) (BigK.again _ hvs.status))
      obtain ⟨t, ht, hts, htn⟩ := ih (P ++ [[q0, q1, q2, q3, q4, q5, q6, q7]])
        (W ++ [[q1, q2, q3, q4, q5, q6, q7, q0]]) Rb' (Lang.tick v 1) hPq hQ' hWq hRb'
        (by simpa using hL) (by simpa using hk) (by simpa using hvs'.tick 1)
      refine ⟨t, Big.fix_again hbody ht, ?_, ?_⟩
      · simpa using hts
      · simp at htn hvn hun ⊢; omega
    · -- skip the byte
      have hkeep : keep c ([q0, q1, q2, q3, q4, q5, q6, q7] :: Q) = keep c Q := by
        simp [keep, List.filter_cons, hc]
      rw [hkeep] at hk ⊢
      obtain ⟨v, hv, hvs, hvn⟩ := skip_spec (Lang.tick u 1) (hus.tick 1)
      have hite : Big (Stmt.ite (.eq 7 r) copyRot (Stmt.rep 8 (.op (.inc 5)))) u (Lang.tick v 1) :=
        Big.ite_eq_false hu7 hr (by cases q0 <;> cases c <;> simp_all) hv
      have hbody : BigK (Stmt.ite (.ne 5 1) (Stmt.block [.op (.read 7 2 5),
          .ite (.eq 7 r) copyRot (Stmt.rep 8 (.op (.inc 5))), .again]) .skip) s
          (Lang.tick (Lang.tick v 1) 1) true :=
        BigK.ite_ne_true hs.r5 hs.r1 hne
          (BigK.block_snoc (l := [_, _]) (Big.block_cons hu hite)
            (BigK.again _ (by simpa using hvs.status)))
      have hvs' : St L a (P ++ [[q0, q1, q2, q3, q4, q5, q6, q7]] ++ Q).flatten (W ++ Rb).flatten
          (8 * (P ++ [[q0, q1, q2, q3, q4, q5, q6, q7]]).length) (8 * W.length) R
          (Lang.tick (Lang.tick v 1) 1) := by
        have := (hvs.tick 1).tick 1
        simp only [List.append_assoc, List.singleton_append, List.length_append,
          List.length_singleton]
        rwa [show 8 * (P.length + 1) = 8 * P.length + 8 by omega]
      obtain ⟨t, ht, hts, htn⟩ := ih (P ++ [[q0, q1, q2, q3, q4, q5, q6, q7]]) W Rb
        (Lang.tick (Lang.tick v 1) 1) hPq hQ' hW hRb (by simpa using hL) hk hvs'
      refine ⟨t, Big.fix_again hbody ht, ?_, ?_⟩
      · simpa using hts
      · simp at htn hvn hun ⊢; omega

theorem keep_length_add : ∀ (U : List (List Bool)),
    (keep false U).length + (keep true U).length = U.length
  | [] => rfl
  | b :: U => by
    have ih := keep_length_add U
    simp only [keep, List.length_map] at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    rcases Bool.eq_false_or_eq_true (b.getD 0 false) with hb | hb <;>
      simp only [hb, beq_self_eq_true, List.length_cons] <;> simp at ih ⊢ <;> omega

theorem keep_bytes {U : List (List Bool)} (hU : Bytes U) (c : Bool) : Bytes (keep c U) := by
  intro b hb
  simp only [keep, List.mem_map, List.mem_filter] at hb
  obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hb
  exact length_rot (hU x hx)

theorem passS_bytes {U : List (List Bool)} (hU : Bytes U) : Bytes (passS U) :=
  (keep_bytes hU false).append (keep_bytes hU true)

theorem length_passS (U : List (List Bool)) : (passS U).length = U.length := by
  simp [passS, keep_length_add]

theorem setI_spec {L a I J R : Nat} {S D : List Bool} (s : State) (hs : St L a S D I J R s) :
    ∃ t, Big (.op (.const 5 0)) s t ∧ St L a S D 0 J R t ∧ t.steps = s.steps + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, h12, h13, h14, h15⟩ := hs
  refine ⟨exec (Op.const 5 0).instr s, Big.op _ _ ?_, ?_, ?_⟩
  · simp [*, exec, State.next, setReg]
  · constructor <;> simp [*, exec, State.next, setReg]
  · simp [*, exec, State.next, setReg]

theorem setJ_spec {L a I J R : Nat} {S D : List Bool} (s : State) (hs : St L a S D I J R s) :
    ∃ t, Big (.op (.const 6 0)) s t ∧ St L a S D I 0 R t ∧ t.steps = s.steps + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, h12, h13, h14, h15⟩ := hs
  refine ⟨exec (Op.const 6 0).instr s, Big.op _ _ ?_, ?_, ?_⟩
  · simp [*, exec, State.next, setReg]
  · constructor <;> simp [*, exec, State.next, setReg]
  · simp [*, exec, State.next, setReg]

theorem hp_swap {a : Nat} {S D : List Bool} (ha : a ≤ 1) : hp (1 - a) D S = hp a S D := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> rfl

theorem swap_spec {L a I J R : Nat} {S D : List Bool} (s : State) (hs : St L a S D I J R s) :
    ∃ t, Big (Stmt.block [.op (.copy 4 2), .op (.copy 2 3), .op (.copy 3 4)]) s t ∧
      St L (1 - a) D S I J R t ∧ t.steps = s.steps + 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, h12, h13, h14, h15⟩ := hs
  have h1a : 1 - (1 - a) = a := by omega
  refine ⟨?t, ?big, ?st, ?steps⟩
  case big => big_auto'
  case st =>
    constructor <;> simp [*, exec, State.next, setReg, hp_swap] <;> omega
  case steps => simp [*, exec, State.next, setReg]

theorem pass_spec {L a I J R : Nat} {U Rb : List (List Bool)} (s : State) (hU : Bytes U)
    (hRb : Bytes Rb) (hL : L = 8 * U.length) (hlen : Rb.length = U.length)
    (hs : St L a U.flatten Rb.flatten I J R s) :
    ∃ t, Big pass s t ∧ St L (1 - a) (passS U).flatten U.flatten L L R t ∧
      t.steps = s.steps + 48 * U.length + 8 := by
  have hk := keep_length_add U
  obtain ⟨u1, hu1, hs1, hn1⟩ := setI_spec s hs
  obtain ⟨u2, hu2, hs2, hn2⟩ := setJ_spec u1 hs1
  obtain ⟨u3, hu3, hs3, hn3⟩ := scan_spec (r := 11) (c := false) (Or.inl ⟨rfl, rfl⟩) U [] [] Rb u2
    (fun _ h => by simp at h) hU (fun _ h => by simp at h) hRb (by simpa using hL)
    (by omega) (by simpa using hs2)
  obtain ⟨u4, hu4, hs4, hn4⟩ := setI_spec u3 hs3
  have hRb' : Bytes (Rb.drop (keep false U).length) := fun b hb => hRb b (List.mem_of_mem_drop hb)
  obtain ⟨u5, hu5, hs5, hn5⟩ := scan_spec (r := 12) (c := true) (Or.inr ⟨rfl, rfl⟩) U []
    (keep false U) (Rb.drop (keep false U).length) u4
    (fun _ h => by simp at h) hU (keep_bytes hU false) hRb' (by simpa using hL)
    (by simp; omega) (by simpa using hs4)
  have hnil : (Rb.drop (keep false U).length).drop (keep true U).length = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp; omega
  rw [hnil] at hs5
  obtain ⟨u6, hu6, hs6, hn6⟩ := swap_spec u5 hs5
  refine ⟨u6, ?_, ?_, ?_⟩
  · exact Big.block_cons hu1 (Big.block_cons hu2 (Big.block_cons hu3 (Big.block_cons hu4
      (Big.block_cons hu5 hu6))))
  · have e1 : 8 * (keep false U ++ keep true U).length = L := by simp; omega
    have e2 : 8 * ((keep false U).length + (keep true U).length) = L := by omega
    simpa [passS, e2] using hs6
  · omega

theorem incR_spec {L a I J R : Nat} {S D : List Bool} (s : State) (hs : St L a S D I J R s) :
    ∃ t, Big (.op (.inc 9)) s t ∧ St L a S D I J (R + 1) t ∧ t.steps = s.steps + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, h12, h13, h14, h15⟩ := hs
  refine ⟨exec (Op.inc 9).instr s, Big.op _ _ ?_, ?_, ?_⟩
  · simp [*, exec, State.next, setReg]
  · constructor <;> simp [*, exec, State.next, setReg]
  · simp [*, exec, State.next, setReg]

theorem passesS_succ' : ∀ (m : Nat) (U : List (List Bool)), passesS m (passS U) = passesS (m + 1) U
  | 0, _ => rfl
  | m + 1, U => by rw [passesS, passesS_succ' m U]; rfl

theorem length_passesS : ∀ (m : Nat) (U : List (List Bool)), (passesS m U).length = U.length
  | 0, _ => rfl
  | m + 1, U => by rw [passesS, length_passS, length_passesS m U]

theorem passesS_bytes {U : List (List Bool)} (hU : Bytes U) : ∀ m, Bytes (passesS m U)
  | 0 => hU
  | m + 1 => passS_bytes (passesS_bytes hU m)

theorem passes_spec {L n : Nat} (hL : L = 8 * n) :
    ∀ (m k : Nat) (U Rb : List (List Bool)) (s : State) (I J : Nat), k + m = 8 → Bytes U →
      Bytes Rb → U.length = n → Rb.length = n →
      St L (k % 2) U.flatten Rb.flatten I J k s →
      ∃ t W I' J', Big passes s t ∧ St L 0 (passesS m U).flatten W I' J' 8 t ∧
        t.steps = s.steps + m * (48 * n + 11) + 1 := by
  intro m
  induction m with
  | zero =>
    intro k U Rb s I J hk _ _ _ _ hs
    simp only [Nat.add_zero] at hk
    subst hk
    refine ⟨Lang.tick s 1, Rb.flatten, I, J,
      Big.fix_done (Big.ite_ne_false hs.r9 hs.r10 rfl (Big.skip _)), ?_, by simp⟩
    simpa [passesS] using hs.tick 1
  | succ m ih =>
    intro k U Rb s I J hk hU hRb hUn hRbn hs
    have hne : ((k : Nat) : Int) ≠ 8 := by omega
    obtain ⟨u, hu, hus, hun⟩ := pass_spec (Lang.tick s 1) hU hRb (by omega) (by omega) (hs.tick 1)
    obtain ⟨w, hw, hws, hwn⟩ := incR_spec u hus
    have hbody : BigK (Stmt.ite (.ne 9 10) (Stmt.block [pass, .op (.inc 9), .again]) .skip) s
        (Lang.tick w 1) true :=
      BigK.ite_ne_true hs.r9 hs.r10 hne
        (BigK.block_snoc (l := [_, _]) (Big.block_cons hu (Big.block_cons hw (Big.skip _)))
          (BigK.again _ hws.status))
    have hpar : 1 - k % 2 = (k + 1) % 2 := by omega
    rw [hpar] at hws
    obtain ⟨t, W, I', J', ht, hts, htn⟩ := ih (k + 1) (passS U) U (Lang.tick w 1) L L (by omega)
      (passS_bytes hU) hU (by rw [length_passS]; exact hUn) hUn (hws.tick 1)
    rw [passesS_succ'] at hts
    refine ⟨t, W, I', J', Big.fix_again hbody ht, hts, ?_⟩
    simp at htn hwn hun ⊢
    rw [Nat.succ_mul]
    omega

theorem replicate_bytes (n : Nat) :
    (List.replicate n (List.replicate 8 false)).flatten = List.replicate (8 * n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show 8 * (n + 1) = 8 + 8 * n by omega,
      List.replicate_append_replicate]

/-- The definitions and the second vector, from any state shaped like the start of
a run. It is stated for such a state, rather than for `init x` itself, so that
`simp` works with the facts about it and does not unfold the start state. -/
theorem setup_spec (x : List (List Bool)) (hx : Bytes x) (s : State)
    (h0 : s.regs 0 = .vec 0) (hr : ∀ r, r ≠ 0 → s.regs r = .num 0)
    (hh : s.heap = [x.flatten]) (hst : s.status = .running) (hsteps : s.steps = 0) :
    ∃ u, Big (Stmt.block (vars ++ [.op (.mkvec 3 1)])) s u ∧
      St (8 * x.length) 0 x.flatten (List.replicate x.length (List.replicate 8 false)).flatten
        0 0 0 u ∧ u.steps = 13 + 16 * x.length := by
  have hlen := length_flatten_bytes hx
  rw [replicate_bytes]
  simp only [vars, List.cons_append, List.nil_append]
  refine ⟨?t, ?big, ?st, ?steps⟩
  case big => big_auto'
  case st =>
    constructor <;> simp [h0, hr, hh, hst, hsteps, hlen, hp, exec, State.next, State.cells?, setReg]
  case steps =>
    simp [h0, hr, hh, hst, hsteps, hlen, exec, State.next, State.cells?, setReg]; omega

theorem init_regs (x : List (List Bool)) : ∀ r, r ≠ 0 → (init x).regs r = .num 0 := by
  intro r h
  simp only [init, State.init, initRegs, if_neg h]

theorem body_spec (x : List (List Bool)) (hx : Bytes x) :
    ∃ t W, Big program.main (init x) t ∧ t.regs 0 = .vec 0 ∧
      t.heap = [(radix 8 x).flatten, W] ∧ t.steps = 400 * x.length + 102 := by
  obtain ⟨u, hu, hus, hun⟩ := setup_spec x hx (init x) rfl (init_regs x) rfl rfl rfl
  obtain ⟨t, W, I', J', ht, hts, htn⟩ := passes_spec (n := x.length) rfl 8 0 x (List.replicate x.length (List.replicate 8 false)) u 0 0 rfl hx
    (fun b hb => by rw [List.eq_of_mem_replicate hb]; rfl) rfl (by simp) (by simpa using hus)
  refine ⟨t, W, ?_, hts.r0, ?_, ?_⟩
  · rw [main_eq, show vars ++ [.op (.mkvec 3 1), passes] =
      (vars ++ [.op (.mkvec 3 1)]) ++ [passes] by simp]
    exact Big.block_append hu (Big.block_cons ht (Big.skip _))
  · rw [hts.heap, passesS_eight hx]; rfl
  · rw [htn, hun]; omega

theorem program_spec (x : List (List Bool)) (hx : Bytes x) :
    ∃ f, (run program.code f (init x)).status = .halted ∧
      (run program.code f (init x)).steps ≤ 0 * x.length * x.length + 400 * x.length + 103 ∧
      Correct x (run program.code f (init x)) := by
  obtain ⟨t, W, ht, h0, hheap, hts⟩ := body_spec x hx
  obtain ⟨f, hf, hfs, hfr, hfh, -, -⟩ := Scheme.Program.run ht rfl rfl
  refine ⟨f, hf, by rw [hfs, hts]; omega, 0, radix 8 x, by rw [hfr, h0], by rw [hfh, hheap]; rfl,
    radix_perm 8 x, radix_sorted hx⟩

theorem certificate : Certified problem program 400103 1 :=
  certify_of_quadratic program 0 400 103 (by decide +kernel) (by decide +kernel) program_spec

end BetterBoundSubmission
