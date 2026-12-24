import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Problems.ThreeSat.Task

set_option linter.unusedSimpArgs false

/-!
# The reference program for `three-sat`

It tries all 4096 choices of the 12 unknowns, one after another. The choice is
a vector of 12 bits, `choice`, that starts as all 0 and is stepped like a binary
counter: unknown `v` is true when bit `v` is 1. For each choice it checks the
conditions in order and stops checking that choice at the first condition that
fails. For a statement, it works out the unknown's number from its 4 bits by
counting up (adding 1, 2, 4 and 8 for the bits that are 1), reads the choice's
bit there and compares it with the wanted value. If every condition holds, the
answer is 1. When the counter wraps round to all 0 again, every choice has
failed and the answer is 0. Its work grows in step with the number of
conditions, times 4096. This file uses only Lean's core library.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `row`, the input; 1 `len`, its length; 2 `twelve`;
3 `one`; 4 `zero`; 5 `choice`, the counter (vector 1); 6 `pos`, the cell of the
row being read; 7 `sat`, whether the conditions checked so far hold (in `check`)
or whether some statement of this condition holds (inside a condition); 8 `idx`,
an unknown's number; 9 `bit`, a bit read; 10 `val`, the choice's bit for the
unknown; 11 `k`, the counter's cell being stepped; 12 `answer`.
-/

namespace BetterBound.Problems.ThreeSat

open BetterBound BetterBound.Lang BetterBound.Scheme

/-! ## General facts

Facts about lists, the numbers that lists of bits spell, and repeated additions
of one. Nothing here is about this program. -/

/-- Keep casts outside, as `SortBytes/Swaps.lean` explains. -/
theorem pull_add_one (a : Nat) : (a : Int) + 1 = ((a + 1 : Nat) : Int) := by omega

attribute [-simp] Int.natCast_add Int.natCast_mul
attribute [local simp] pull_add_one

theorem drop_after {α : Type} {x L M : List α} {P : Nat} (h : x.drop P = L ++ M) :
    x.drop (P + L.length) = M := by
  rw [← List.drop_drop, h]; simp

theorem getElem?_of_drop {α : Type} {x L M : List α} {P j : Nat} (h : x.drop P = L ++ M)
    (hj : j < L.length) : x[P + j]? = L[j]? := by
  rw [← List.getElem?_drop, h, List.getElem?_append_left hj]

theorem length_of_drop {α : Type} {x L : List α} {P : Nat} (h : x.drop P = L)
    (hP : P ≤ x.length) : x.length = P + L.length := by
  rw [← h, List.length_drop]; omega

/-- A row of `K` equal bits, then `L`. -/
theorem ofBits_replicate_append (b : Bool) (L : List Bool) :
    ∀ K, ofBits (List.replicate K b ++ L) = (if b then 2 ^ K - 1 else 0) + 2 ^ K * ofBits L
  | 0 => by cases b <;> simp
  | K + 1 => by
    have ih := ofBits_replicate_append b L K
    have hp : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    simp only [List.replicate_succ, List.cons_append, ofBits, ih, Nat.pow_succ]
    cases b <;> simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] <;> omega

theorem ofBits_lt : ∀ l : List Bool, ofBits l < 2 ^ l.length
  | [] => by simp [ofBits]
  | b :: bs => by
    have := ofBits_lt bs
    simp only [ofBits, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- Two rows of bits of the same length that spell the same number are equal. -/
theorem ofBits_inj : ∀ (a b : List Bool), a.length = b.length → ofBits a = ofBits b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, e => by
    simp only [ofBits] at e
    have hxy : x = y := by cases x <;> cases y <;> simp at e ⊢ <;> omega
    subst hxy
    have : ofBits xs = ofBits ys := by cases x <;> simp at e <;> omega
    rw [ofBits_inj xs ys (by simpa using h) this]

theorem set_replicate_append (K : Nat) (r v : Bool) (R : List Bool) :
    (List.replicate K false ++ r :: R).set K v = List.replicate K false ++ v :: R := by
  rw [List.set_append_right _ _ (by simp)]; simp

/-- `k` additions of one to register `r`, as `(set! x (+ x k))` translates to. -/
theorem rep_inc (r : Reg) : ∀ (k n : Nat) (s : State), s.status = .running →
    s.regs r = .num (n : Int) →
    ∃ t, Big (Stmt.rep k (.op (.inc r))) s t ∧ t.status = .running ∧ t.heap = s.heap ∧
      t.steps = s.steps + k ∧ t.regs r = .num ((n + k : Nat) : Int) ∧
      ∀ r', r' ≠ r → t.regs r' = s.regs r'
  | 0, n, s, _, hr => ⟨s, Big.skip _, by assumption, rfl, rfl, by simpa using hr, fun _ _ => rfl⟩
  | k + 1, n, s, hs, hr => by
    have hu : Big (.op (.inc r)) s (exec (Op.inc r).instr s) :=
      Big.op _ _ (by simp [exec, hr, State.next, hs])
    obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := rep_inc r k (n + 1) (exec (Op.inc r).instr s)
      (by simp [exec, hr, State.next, hs]) (by simp [exec, hr, State.next, setReg])
    refine ⟨t, Big.rep_succ hu ht, h1, by simp [h2, exec, hr, State.next], ?_, ?_, ?_⟩
    · simp [h3, exec, hr, State.next]; omega
    · rw [h4]; congr 2; omega
    · intro r' hr'
      rw [h5 r' hr']; simp [exec, hr, State.next, setReg, hr']

/-- `(set! x (+ x k))` adds `k` to `x` in `k` steps and changes nothing else. -/
theorem bump_spec (r : Reg) (k n : Nat) (s : State) (hk : 1 ≤ k) (hs : s.status = .running)
    (hr : s.regs r = .num (n : Int)) :
    ∃ t, Big (Scheme.bump r k true) s t ∧ t.status = .running ∧ t.heap = s.heap ∧
      t.steps = s.steps + k ∧ t.regs r = .num ((n + k : Nat) : Int) ∧
      ∀ r', r' ≠ r → t.regs r' = s.regs r' := by
  unfold Scheme.bump
  by_cases h1 : k = 1
  · subst h1
    refine ⟨exec (Op.inc r).instr s, Big.op _ _ (by simp [exec, hr, State.next, hs]), ?_, ?_, ?_,
      ?_, ?_⟩
    all_goals simp_all [exec, State.next, setReg]
  · simp only [h1, ite_false]
    exact rep_inc r k n s hs hr

/-! ## The program -/

/-- The reference program. `literal` reads one statement and sets `sat` to 1 if
it holds for the choice; `check` goes through the conditions while they hold;
`bump` steps the counter; `search` checks one choice and moves to the next. -/
def reference : Scheme.Program := scheme! "
(define (three-sat row)
  (define len (vector-length row))
  (define twelve 12)
  (define one 1)
  (define zero 0)
  (define choice 0)
  (define pos 0)
  (define sat 0)
  (define idx 0)
  (define bit 0)
  (define val 0)
  (define k 0)
  (define answer 0)
  (define (literal)
    (set! idx 0)
    (set! bit (vector-ref row pos))
    (set! pos (+ pos 1))
    (if (= bit one) (set! idx (+ idx 1)))
    (set! bit (vector-ref row pos))
    (set! pos (+ pos 1))
    (if (= bit one) (set! idx (+ idx 2)))
    (set! bit (vector-ref row pos))
    (set! pos (+ pos 1))
    (if (= bit one) (set! idx (+ idx 4)))
    (set! bit (vector-ref row pos))
    (set! pos (+ pos 1))
    (if (= bit one) (set! idx (+ idx 8)))
    (set! val (vector-ref choice idx))
    (set! bit (vector-ref row pos))
    (set! pos (+ pos 1))
    (if (= val bit) (set! sat 1)))
  (define (check)
    (if (not (= pos len))
        (begin
          (set! sat 0)
          (literal)
          (literal)
          (literal)
          (if (= sat one) (check)))))
  (define (bump)
    (if (not (= k twelve))
        (begin
          (set! bit (vector-ref choice k))
          (if (= bit one)
              (begin
                (vector-set! choice k zero)
                (set! k (+ k 1))
                (bump))
              (vector-set! choice k one)))))
  (define (search)
    (set! pos 0)
    (set! sat 1)
    (check)
    (if (= sat one)
        (set! answer 1)
        (begin
          (set! k 0)
          (bump)
          (if (not (= k twelve)) (search)))))
  (set! choice (make-vector twelve 0))
  (search)
  answer)"

/-! ## What it translates to -/

/-- Reading one bit of an unknown's number, worth `k`: `bit`, `pos`, `idx`. -/
def bitStmts (k : Nat) : List Stmt :=
  [.op (.read 9 0 6), .op (.inc 6), .ite (.eq 9 3) (Scheme.bump 8 k true) .skip]

/-- The end of `literal`: read the choice's bit and the wanted value. -/
def lastStmts : List Stmt :=
  [.op (.read 10 5 8), .op (.read 9 0 6), .op (.inc 6), .ite (.eq 10 9) (.op (.const 7 1)) .skip]

/-- `literal`. -/
def literal : Stmt :=
  Stmt.block ([.op (.const 8 0)] ++ bitStmts 1 ++ bitStmts 2 ++ bitStmts 4 ++ bitStmts 8 ++
    lastStmts)

/-- `check`. -/
def checkBody : Stmt :=
  .ite (.ne 6 1) (Stmt.block [.op (.const 7 0), literal, literal, literal,
    .ite (.eq 7 3) .again .skip]) .skip

/-- `bump`. -/
def bumpBody : Stmt :=
  .ite (.ne 11 2) (Stmt.block [.op (.read 9 5 11),
    .ite (.eq 9 3) (Stmt.block [.op (.write 5 11 4), .op (.inc 11), .again])
      (.op (.write 5 11 3))]) .skip

/-- The end of `search`: answer 1, or step the counter and go on unless it
wrapped. -/
def decideChoice : Stmt :=
  .ite (.eq 7 3) (.op (.const 12 1))
    (Stmt.block [.op (.const 11 0), .fix bumpBody, .ite (.ne 11 2) .again .skip])

/-- `search`. -/
def searchBody : Stmt :=
  Stmt.block [.op (.const 6 0), .op (.const 7 1), .fix checkBody, decideChoice]

/-- The program's twelve definitions. -/
def defs : List Stmt := [.op (.len 1 0), .op (.const 2 12), .op (.const 3 1), .op (.const 4 0),
  .op (.const 5 0), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 0), .op (.const 11 0), .op (.const 12 0)]

theorem reference_main : reference.main =
    .seq (Stmt.block (defs ++ [.op (.mkvec 5 2), .fix searchBody])) (.op (.copy 0 12)) := by
  decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-! ## Its proof -/

/-- A statement holds for the choice `a`, as a `Bool`. -/
def Literal.ok (a : List Bool) (l : Literal) : Bool := a.getD l.v false == l.b

/-- A condition holds for the choice `a`, as a `Bool`. -/
def Clause.ok (a : List Bool) (c : Clause) : Bool := c.1.ok a || c.2.1.ok a || c.2.2.ok a

theorem Clause.ok_iff (a : List Bool) (c : Clause) : c.ok a = true ↔ c.holds a := by
  simp [Clause.ok, Clause.holds, Literal.ok, Literal.holds, Bool.or_assoc]

theorem all_ok_iff (a : List Bool) (cs : List Clause) :
    cs.all (Clause.ok a) = true ↔ ∀ c ∈ cs, c.holds a := by
  simp [Clause.ok_iff]

/-- What the program keeps in its registers: the row `x`, the choice `A`, the
row's cell `P`, the flag `S` and the counter's cell `K`. Registers 8, 9 and 10
are scratch. -/
structure Is (x A : List Bool) (P S K : Nat) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = [x, A]
  len : A.length = 12
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num (x.length : Int)
  r2 : s.regs 2 = .num 12
  r3 : s.regs 3 = .num 1
  r4 : s.regs 4 = .num 0
  r5 : s.regs 5 = .vec 1
  r6 : s.regs 6 = .num (P : Int)
  r7 : s.regs 7 = .num (S : Int)
  r11 : s.regs 11 = .num (K : Int)
  r12 : s.regs 12 = .num 0

theorem Is.tick {x A : List Bool} {P S K : Nat} {s : State} (h : Is x A P S K s) (k : Nat) :
    Is x A P S K (Lang.tick s k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- Solve `Big c s ?t` for straight-line `c` (as `big_auto` in `SortBytes`). -/
macro "sat_big" : tactic => `(tactic| (repeat' first
  | exact Big.skip _
  | (apply Big.op; simp_all [Op.instr, exec, State.next, State.cells?, setReg])
  | apply Big.block_cons
  | apply Big.seq))

/-- One bit of an unknown's number, worth `k`: `idx` grows by `k` if the bit
is 1. -/
theorem bit_step {x A : List Bool} {P S K I k : Nat} {b : Bool} {s : State}
    (h : Is x A P S K s) (h8 : s.regs 8 = .num (I : Int)) (hk : 1 ≤ k) (hb : x[P]? = some b) :
    ∃ t, Big (Stmt.block (bitStmts k)) s t ∧ Is x A (P + 1) S K t ∧
      t.regs 8 = .num ((I + if b then k else 0 : Nat) : Int) ∧ t.steps ≤ s.steps + 3 + k := by
  obtain ⟨u, hu, hu1, hu8, hu9, hus⟩ : ∃ u,
      Big (Stmt.block [.op (.read 9 0 6), .op (.inc 6)]) s u ∧ Is x A (P + 1) S K u ∧
      u.regs 8 = .num (I : Int) ∧ u.regs 9 = .num (if b then 1 else 0) ∧
      u.steps = s.steps + 2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := h
    refine ⟨?t, ?big, ?is, ?r8, ?r9, ?st⟩
    case big => sat_big
    case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg]
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  cases b with
  | true =>
    obtain ⟨v, hv, hv1, hv2, hv3, hv4, hv5⟩ :=
      bump_spec 8 k I (Lang.tick u 1) hk (by simp [hu1.status]) (by simpa using hu8)
    have hite : Big (.ite (.eq 9 3) (Scheme.bump 8 k true) .skip) u v :=
      Big.ite_eq_true hu9 hu1.r3 (by simp) hv
    refine ⟨v, Big.block_append (l₁ := [_, _]) hu (Big.block_cons hite (Big.skip _)), ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := hu1
      constructor <;> simp_all
    · simpa using hv4
    · simp at hv3; omega
  | false =>
    have hite : Big (.ite (.eq 9 3) (Scheme.bump 8 k true) .skip) u (Lang.tick (Lang.tick u 1) 1) :=
      Big.ite_eq_false hu9 hu1.r3 (by simp) (Big.skip _)
    refine ⟨_, Big.block_append (l₁ := [_, _]) hu (Big.block_cons hite (Big.skip _)),
      (hu1.tick 1).tick 1, by simpa using hu8, ?_⟩
    simp; omega

theorem decode : ∀ v, v < 16 →
    0 + (if v % 2 = 1 then 1 else 0) + (if v / 2 % 2 = 1 then 2 else 0) +
      (if v / 2 / 2 % 2 = 1 then 4 else 0) + (if v / 2 / 2 / 2 % 2 = 1 then 8 else 0) = v := by
  decide

theorem length_bits (l : Literal) : l.bits.length = 5 := by
  simp [Literal.bits, length_digits]

/-- The three reads at the end of `literal`: the choice's bit for unknown `v`
and the wanted value `b`. -/
theorem last_reads {x A : List Bool} {P S K v : Nat} {a b : Bool} {s : State}
    (h : Is x A P S K s) (h8 : s.regs 8 = .num (v : Int)) (hA : A[v]? = some a)
    (hb : x[P]? = some b) :
    ∃ w, Big (Stmt.block [.op (.read 10 5 8), .op (.read 9 0 6), .op (.inc 6)]) s w ∧
      Is x A (P + 1) S K w ∧ w.regs 9 = .num (if b then 1 else 0) ∧
      w.regs 10 = .num (if a then 1 else 0) ∧ w.steps = s.steps + 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := h
  refine ⟨?t, ?big, ?is, ?r9, ?r10, ?st⟩
  case big => sat_big
  case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg]
  all_goals simp_all [exec, State.next, State.cells?, setReg]

/-- `literal` reads the statement `l` at cell `P` and sets `sat` to 1 if it holds
for the choice `A`. -/
theorem literal_spec {x A M : List Bool} {P S K : Nat} {l : Literal} {s : State}
    (h : Is x A P S K s) (hd : x.drop P = l.bits ++ M) (hv : l.v < 12) :
    ∃ t, Big literal s t ∧ Is x A (P + 5) (if l.ok A then 1 else S) K t ∧
      t.steps ≤ s.steps + 33 := by
  have hx : ∀ j, j < 5 → x[P + j]? = l.bits[j]? := fun j hj =>
    getElem?_of_drop hd (by rw [length_bits]; exact hj)
  have hbits : l.bits = [decide (l.v % 2 = 1), decide (l.v / 2 % 2 = 1),
      decide (l.v / 2 / 2 % 2 = 1), decide (l.v / 2 / 2 / 2 % 2 = 1), l.b] := by
    simp [Literal.bits, digits]
  rw [hbits] at hx
  have hx0 := hx 0 (by omega)
  have hx1 := hx 1 (by omega)
  have hx2 := hx 2 (by omega)
  have hx3 := hx 3 (by omega)
  have hx4 := hx 4 (by omega)
  simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at hx0 hx1 hx2 hx3 hx4
  obtain ⟨u, hu, hu1, hu8, hus⟩ : ∃ u, Big (.op (.const 8 0)) s u ∧ Is x A P S K u ∧
      u.regs 8 = .num ((0 : Nat) : Int) ∧ u.steps = s.steps + 1 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := h
    refine ⟨_, Big.op _ _ (by simp [exec, State.next, h1]), ?_, ?_, ?_⟩
    · constructor <;> simp_all [exec, State.next, State.cells?, setReg]
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  obtain ⟨t1, ht1, ht1i, ht18, ht1s⟩ := bit_step (k := 1) hu1 hu8 (by omega) hx0
  obtain ⟨t2, ht2, ht2i, ht28, ht2s⟩ := bit_step (k := 2) ht1i ht18 (by omega) hx1
  obtain ⟨t3, ht3, ht3i, ht38, ht3s⟩ := bit_step (k := 4) ht2i ht28 (by omega) hx2
  obtain ⟨t4, ht4, ht4i, ht48, ht4s⟩ := bit_step (k := 8) ht3i ht38 (by omega) hx3
  have hidx : t4.regs 8 = .num (l.v : Int) := by
    rw [ht48]; simp only [decide_eq_true_eq]; rw [decode l.v (by omega)]
  have hA : A[l.v]? = some (A.getD l.v false) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ht4i.len]; exact hv)]
    rfl
  have hx4' : x[P + 1 + 1 + 1 + 1]? = some l.b := by rw [← hx4]
  obtain ⟨w, hw, hw1, hw9, hw10, hws⟩ := last_reads ht4i hidx hA hx4'
  have hpre : Big (Stmt.block ([.op (.const 8 0)] ++ bitStmts 1 ++ bitStmts 2 ++ bitStmts 4 ++
      bitStmts 8 ++ [.op (.read 10 5 8), .op (.read 9 0 6), .op (.inc 6)])) s w := by
    simp only [List.append_assoc, List.singleton_append]
    exact Big.block_cons hu (Big.block_append ht1 (Big.block_append ht2 (Big.block_append ht3
      (Big.block_append ht4 hw))))
  have hlast : ∀ {c : Stmt} {r : State}, Big (Stmt.block [.ite (.eq 10 9) (.op (.const 7 1)) .skip]) w r →
      Big literal s r := by
    intro c r hr
    have := Big.block_append hpre hr
    simpa [literal, lastStmts, List.append_assoc] using this
  by_cases hok : A.getD l.v false = l.b
  · have hc : Big (.op (.const 7 1)) (Lang.tick w 1) (exec (Op.const 7 1).instr (Lang.tick w 1)) :=
      Big.op _ _ (by simp [exec, State.next, hw1.status])
    have hite := Big.ite_eq_true (e := .skip) hw10 hw9 (by rw [hok]) hc
    refine ⟨_, hlast (c := .skip) (Big.block_cons hite (Big.skip _)), ?_, ?_⟩
    · have hok' : l.ok A = true := by simp only [Literal.ok]; exact beq_iff_eq.mpr hok
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := hw1
      constructor <;> simp_all [exec, State.next, State.cells?, setReg]
    · simp [exec, State.next]; omega
  · have hne : (if A.getD l.v false then (1 : Int) else 0) ≠ (if l.b then 1 else 0) := by
      revert hok; cases A.getD l.v false <;> cases l.b <;> simp
    have hite := Big.ite_eq_false (t := .op (.const 7 1)) hw10 hw9 hne (Big.skip _)
    refine ⟨_, hlast (c := .skip) (Big.block_cons hite (Big.skip _)), ?_, ?_⟩
    · have hok' : l.ok A = false := by simp only [Literal.ok]; exact beq_eq_false_iff_ne.mpr hok
      simpa [hok'] using (hw1.tick 1).tick 1
    · simp; omega

theorem or3_ite (a b c : Bool) :
    (if c then 1 else if b then 1 else if a then 1 else 0 : Nat) = (if (a || b || c) then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem clause_ok_eq (A : List Bool) (c : Clause) :
    (if c.2.2.ok A then 1 else if c.2.1.ok A then 1 else if c.1.ok A then 1 else 0 : Nat) =
      (if c.ok A then 1 else 0) := by
  exact or3_ite _ _ _

/-- The three `literal`s of one condition, after `sat` is set to 0: `sat` ends
as 1 exactly when the condition holds. -/
theorem clause_spec {x A M : List Bool} {P S K : Nat} {c : Clause} {s : State}
    (h : Is x A P S K s) (hd : x.drop P = c.bits ++ M)
    (hv : c.1.v < 12 ∧ c.2.1.v < 12 ∧ c.2.2.v < 12) :
    ∃ t, Big (Stmt.block [.op (.const 7 0), literal, literal, literal]) s t ∧
      Is x A (P + 15) (if c.ok A then 1 else 0) K t ∧ t.steps ≤ s.steps + 100 := by
  obtain ⟨u, hu, hu1, hus⟩ : ∃ u, Big (.op (.const 7 0)) s u ∧ Is x A P 0 K u ∧
      u.steps = s.steps + 1 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := h
    refine ⟨_, Big.op _ _ (by simp [exec, State.next, h1]), ?_, ?_⟩
    · constructor <;> simp_all [exec, State.next, State.cells?, setReg]
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  have hd1 : x.drop P = c.1.bits ++ (c.2.1.bits ++ (c.2.2.bits ++ M)) := by
    rw [hd]; simp [Clause.bits]
  have hd2 := drop_after hd1
  have hd3 := drop_after hd2
  rw [length_bits] at hd2 hd3
  obtain ⟨t1, ht1, ht1i, ht1s⟩ := literal_spec hu1 hd1 hv.1
  obtain ⟨t2, ht2, ht2i, ht2s⟩ := literal_spec ht1i hd2 hv.2.1
  obtain ⟨t3, ht3, ht3i, ht3s⟩ := literal_spec ht2i hd3 hv.2.2
  rw [clause_ok_eq] at ht3i
  exact ⟨t3, Big.block_cons hu (Big.block_cons ht1 (Big.block_cons ht2 (Big.block_cons ht3
    (Big.skip _)))), by simpa [Nat.add_assoc] using ht3i, by omega⟩

/-- `check` goes through the conditions `rest`, whose bits are the row from cell
`P` on, while they hold. `sat` ends as 1 exactly when all of them hold. -/
theorem check_loop (x A : List Bool) (K : Nat) : ∀ (rest : List Clause) (P : Nat) (s : State),
    Is x A P 1 K s → x.drop P = rest.flatMap Clause.bits → P ≤ x.length → Valid rest →
    ∃ t P', Big (.fix checkBody) s t ∧ Is x A P' (if rest.all (Clause.ok A) then 1 else 0) K t ∧
      t.steps ≤ s.steps + 104 * rest.length + 1
  | [], P, s, hs, hd, hP, _ => by
    have hl := length_of_drop hd hP
    simp at hl
    refine ⟨Lang.tick s 1, P, Big.fix_done (Big.ite_ne_false hs.r6 hs.r1 (by rw [hl]) (Big.skip _)),
      by simpa using hs.tick 1, by simp⟩
  | c :: rest, P, s, hs, hd, hP, hv => by
    have hl := length_of_drop hd hP
    have hcl : c.bits.length = 15 := by simp [Clause.bits, length_bits]
    simp only [List.flatMap_cons, List.length_append, hcl] at hl
    have hne : (P : Int) ≠ (x.length : Int) := by omega
    have hvc := hv c (List.mem_cons_self ..)
    have hvr : Valid rest := fun c' hc' => hv c' (List.mem_cons_of_mem _ hc')
    rw [List.flatMap_cons] at hd
    obtain ⟨u, hu, hu1, hus⟩ := clause_spec (hs.tick 1) hd hvc
    cases hok : c.ok A with
    | true =>
      simp only [hok, ite_true] at hu1
      have hite : BigK (.ite (.eq 7 3) .again .skip) u (Lang.tick (Lang.tick u 1) 1) true :=
        BigK.ite_eq_true hu1.r7 hu1.r3 rfl (BigK.again _ (by simp [hu1.status]))
      have hbody : BigK checkBody s (Lang.tick (Lang.tick u 1) 1) true :=
        BigK.ite_ne_true (e := .skip) hs.r6 hs.r1 hne (BigK.block_snoc (l := [_, _, _, _]) hu hite)
      have hd' := drop_after hd
      rw [hcl] at hd'
      obtain ⟨t, P', ht, ht1, hts⟩ := check_loop x A K rest (P + 15) _ ((hu1.tick 1).tick 1) hd'
        (by omega) hvr
      have hall : (c :: rest).all (Clause.ok A) = rest.all (Clause.ok A) := by
        rw [List.all_cons, hok, Bool.true_and]
      refine ⟨t, P', Big.fix_again hbody ht, by rw [hall]; exact ht1, ?_⟩
      simp at hus hts ⊢; omega
    | false =>
      simp only [hok, Bool.false_eq_true, ite_false] at hu1
      have hite : Big (.ite (.eq 7 3) .again .skip) u (Lang.tick (Lang.tick u 1) 1) :=
        Big.ite_eq_false hu1.r7 hu1.r3 (by decide) (Big.skip _)
      have hbody : Big checkBody s (Lang.tick (Lang.tick (Lang.tick u 1) 1) 1) :=
        Big.ite_ne_true (e := .skip) hs.r6 hs.r1 hne (BigK.block_snoc (l := [_, _, _, _]) hu hite)
      refine ⟨_, P + 15, Big.fix_done hbody, ?_, ?_⟩
      · have hall : (c :: rest).all (Clause.ok A) = false := by
          rw [List.all_cons, hok, Bool.false_and]
        rw [hall]; exact ((hu1.tick 1).tick 1).tick 1
      · simp at hus ⊢; omega

theorem replicate_append_cons {α : Type} (K : Nat) (b : α) (R : List α) :
    List.replicate K b ++ b :: R = List.replicate (K + 1) b ++ R := by
  rw [List.replicate_succ', List.append_assoc]; rfl

/-- Read cell `K` of the counter into `bit`. -/
theorem read_cell {x B : List Bool} {P S K : Nat} {r : Bool} {s : State}
    (h : Is x B P S K s) (hb : B[K]? = some r) :
    ∃ u, Big (.op (.read 9 5 11)) s u ∧ Is x B P S K u ∧ u.regs 9 = .num (if r then 1 else 0) ∧
      u.steps = s.steps + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := h
  refine ⟨_, Big.op _ _ ?_, ?_, ?_, ?_⟩
  · simp_all [exec, State.next, State.cells?, setReg]
  · constructor <;> simp_all [exec, State.next, State.cells?, setReg]
  all_goals simp_all [exec, State.next, State.cells?, setReg]

/-- Write 0 into cell `K` of the counter. -/
theorem write_zero {x B : List Bool} {P S K : Nat} {s : State} (h : Is x B P S K s)
    (hK : K < 12) :
    ∃ u, Big (.op (.write 5 11 4)) s u ∧ Is x (B.set K false) P S K u ∧
      u.steps = s.steps + 1 := by
  have hl : K < B.length := by rw [h.len]; exact hK
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := h
  refine ⟨_, Big.op _ _ ?_, ?_, ?_⟩
  · simp_all [exec, State.next, State.cells?, setReg]
  · constructor <;> simp_all [exec, State.next, State.cells?, setReg]
  all_goals simp_all [exec, State.next, State.cells?, setReg]

/-- Write 1 into cell `K` of the counter. -/
theorem write_one {x B : List Bool} {P S K : Nat} {s : State} (h : Is x B P S K s)
    (hK : K < 12) :
    ∃ u, Big (.op (.write 5 11 3)) s u ∧ Is x (B.set K true) P S K u ∧
      u.steps = s.steps + 1 := by
  have hl : K < B.length := by rw [h.len]; exact hK
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := h
  refine ⟨_, Big.op _ _ ?_, ?_, ?_⟩
  · simp_all [exec, State.next, State.cells?, setReg]
  · constructor <;> simp_all [exec, State.next, State.cells?, setReg]
  all_goals simp_all [exec, State.next, State.cells?, setReg]

/-- Move `k` on to the next cell. -/
theorem next_cell {x B : List Bool} {P S K : Nat} {s : State} (h : Is x B P S K s) :
    ∃ u, Big (.op (.inc 11)) s u ∧ Is x B P S (K + 1) u ∧ u.steps = s.steps + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := h
  refine ⟨_, Big.op _ _ ?_, ?_, ?_⟩
  · simp_all [exec, State.next, State.cells?, setReg]
  · constructor <;> simp_all [exec, State.next, State.cells?, setReg]
  all_goals simp_all [exec, State.next, State.cells?, setReg]

/-- The carry: cell `K` of the counter holds 1, so it turns 0 and `bump` moves on
to cell `K + 1`. -/
theorem carry_step {x R : List Bool} {P S K : Nat} {s : State}
    (h : Is x (List.replicate K false ++ true :: R) P S K s) (hK : K < 12) :
    ∃ t, BigK bumpBody s t true ∧ Is x (List.replicate (K + 1) false ++ R) P S (K + 1) t ∧
      t.steps = s.steps + 6 := by
  have hcell : (List.replicate K false ++ true :: R)[K]? = some true := by
    rw [List.getElem?_append_right (by simp)]; simp
  have hne : (K : Int) ≠ 12 := by omega
  have hset := set_replicate_append K true false R
  rw [replicate_append_cons] at hset
  obtain ⟨u, hu, hu1, hu9, hus⟩ := read_cell (h.tick 1) hcell
  obtain ⟨v, hv, hv1, hvs⟩ := write_zero (hu1.tick 1) hK
  rw [hset] at hv1
  obtain ⟨w, hw, hw1, hws⟩ := next_cell hv1
  have hin : BigK (.ite (.eq 9 3) (Stmt.block [.op (.write 5 11 4), .op (.inc 11), .again])
      (.op (.write 5 11 3))) u (Lang.tick w 1) true :=
    BigK.ite_eq_true hu9 hu1.r3 rfl (BigK.block_snoc (l := [_, _])
      (Big.block_cons hv (Big.block_cons hw (Big.skip _))) (BigK.again _ hw1.status))
  refine ⟨Lang.tick w 1, BigK.ite_ne_true (e := .skip) h.r11 h.r2 hne
    (BigK.block_snoc (l := [_]) (Big.block_cons hu (Big.skip _)) hin), hw1.tick 1, ?_⟩
  simp at hus hvs hws ⊢; omega

/-- No carry: cell `K` of the counter holds 0, so it turns 1 and `bump` stops. -/
theorem last_step {x R : List Bool} {P S K : Nat} {s : State}
    (h : Is x (List.replicate K false ++ false :: R) P S K s) (hK : K < 12) :
    ∃ t, Big bumpBody s t ∧ Is x (List.replicate K false ++ true :: R) P S K t ∧
      t.steps = s.steps + 6 := by
  have hcell : (List.replicate K false ++ false :: R)[K]? = some false := by
    rw [List.getElem?_append_right (by simp)]; simp
  have hne : (K : Int) ≠ 12 := by omega
  have hset := set_replicate_append K false true R
  obtain ⟨u, hu, hu1, hu9, hus⟩ := read_cell (h.tick 1) hcell
  obtain ⟨v, hv, hv1, hvs⟩ := write_one (hu1.tick 1) hK
  rw [hset] at hv1
  have hin : Big (.ite (.eq 9 3) (Stmt.block [.op (.write 5 11 4), .op (.inc 11), .again])
      (.op (.write 5 11 3))) u (Lang.tick v 1) :=
    Big.ite_eq_false hu9 hu1.r3 (by decide) hv
  refine ⟨_, Big.ite_ne_true (e := .skip) h.r11 h.r2 hne
    (BigK.block_snoc (l := [_]) (Big.block_cons hu (Big.skip _)) hin), (hv1.tick 1).tick 1, ?_⟩
  simp at hus hvs ⊢; omega

/-- `bump` adds one to the counter, from cell `K` on, where the cells below `K`
were 1 and are now 0. Either the counter wraps round (`K'` = 12, after the
choice whose cells were all 1), or it holds the number after the old one. -/
theorem bump_loop (x : List Bool) (P S : Nat) : ∀ (j K : Nat) (R : List Bool) (s : State),
    K + j = 12 → R.length = j → Is x (List.replicate K false ++ R) P S K s →
    ∃ t B K', Big (.fix bumpBody) s t ∧ Is x B P S K' t ∧ t.steps ≤ s.steps + 6 * j + 6 ∧
      ((K' = 12 ∧ ofBits (List.replicate K true ++ R) + 1 = 2 ^ 12) ∨
       (K' ≠ 12 ∧ ofBits B = ofBits (List.replicate K true ++ R) + 1))
  | 0, K, R, s, hK, hR, hs => by
    have hK' : K = 12 := by omega
    subst hK'
    have hR' : R = [] := List.eq_nil_of_length_eq_zero hR
    subst hR'
    refine ⟨Lang.tick s 1, _, 12, Big.fix_done (Big.ite_ne_false hs.r11 hs.r2 rfl (Big.skip _)),
      hs.tick 1, by simp, Or.inl ⟨rfl, ?_⟩⟩
    rw [ofBits_replicate_append]; simp [ofBits]
  | j + 1, K, r :: R, s, hK, hR, hs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hR
    cases r with
    | true =>
      obtain ⟨u, hu, hu1, hus⟩ := carry_step hs (by omega)
      obtain ⟨t, B, K', ht, ht1, hts, hr⟩ := bump_loop x P S j (K + 1) R u (by omega) hR hu1
      refine ⟨t, B, K', Big.fix_again hu ht, ht1, by omega, ?_⟩
      rw [replicate_append_cons]; exact hr
    | false =>
      obtain ⟨u, hu, hu1, hus⟩ := last_step hs (by omega)
      refine ⟨u, _, K, Big.fix_done hu, hu1, by omega, Or.inr ⟨by omega, ?_⟩⟩
      have hp : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      rw [ofBits_replicate_append, ofBits_replicate_append]
      simp only [ofBits, Bool.false_eq_true, ite_true, ite_false]
      rw [Nat.mul_add, Nat.mul_add]
      omega

/-- Every choice of 12 unknowns whose number is below the counter's number `A`
leaves some condition failing. -/
def Below (cs : List Clause) (A : List Bool) : Prop :=
  ∀ a : List Bool, a.length = 12 → ofBits a < ofBits A → cs.all (Clause.ok a) = false

/-- What holds at the top of `search`, about to check the choice `A`. -/
structure AtSearch (x : List Bool) (cs : List Clause) (A : List Bool) (s : State) : Prop where
  is : ∃ P S K, Is x A P S K s
  row : x = cs.flatMap Clause.bits
  below : Below cs A

/-- The answer register at the end: 1 if the conditions can all hold, 0 if not. -/
def Answered (cs : List Clause) (t : State) : Prop :=
  (Satisfiable cs ∧ t.regs 12 = .num 1) ∨ (¬ Satisfiable cs ∧ t.regs 12 = .num 0)

/-- If every choice below `A` fails and `A` fails too, every choice up to `A`'s
number fails. -/
theorem below_succ {cs : List Clause} {A : List Bool} (hA : A.length = 12) (h : Below cs A)
    (hall : cs.all (Clause.ok A) = false) :
    ∀ a : List Bool, a.length = 12 → ofBits a < ofBits A + 1 → cs.all (Clause.ok a) = false := by
  intro a ha hlt
  by_cases hl : ofBits a < ofBits A
  · exact h a ha hl
  · have heq : a = A := ofBits_inj a A (by rw [ha, hA]) (by omega)
    rw [heq]; exact hall

/-- One round of `search`: check the choice `A`, then answer 1, or step the
counter and either answer 0 (it wrapped) or go on with the next choice. -/
theorem search_round {x : List Bool} {cs : List Clause} {A : List Bool} {s : State}
    (hv : Valid cs) (h : AtSearch x cs A s) :
    ∃ u, u.steps ≤ s.steps + (104 * cs.length + 85) ∧
      ((Big searchBody s u ∧ u.status = .running ∧ Answered cs u) ∨
       (BigK searchBody s u true ∧ ∃ B, AtSearch x cs B u ∧ ofBits B = ofBits A + 1)) := by
  obtain ⟨⟨P, S, K, hs⟩, hrow, hbelow⟩ := h
  obtain ⟨u, hu, hu1, hus⟩ : ∃ u, Big (Stmt.block [.op (.const 6 0), .op (.const 7 1)]) s u ∧
      Is x A 0 1 K u ∧ u.steps = s.steps + 2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := hs
    refine ⟨?t, ?big, ?is, ?st⟩
    case big => sat_big
    case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg]
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  obtain ⟨t, P', ht, ht1, hts⟩ := check_loop x A K cs 0 u hu1 (by rw [hrow]; simp)
    (by omega) hv
  have hstart : Big (Stmt.block [.op (.const 6 0), .op (.const 7 1), .fix checkBody]) s t :=
    Big.block_append (l₁ := [_, _]) hu (Big.block_cons ht (Big.skip _))
  cases hall : cs.all (Clause.ok A) with
  | true =>
    simp only [hall, ite_true] at ht1
    have hc : Big (.op (.const 12 1)) (Lang.tick t 1) (exec (Op.const 12 1).instr (Lang.tick t 1)) :=
      Big.op _ _ (by simp [exec, State.next, ht1.status])
    have hdec : Big decideChoice t _ := Big.ite_eq_true ht1.r7 ht1.r3 rfl hc
    refine ⟨_, ?_, Or.inl ⟨BigK.block_snoc (l := [_, _, _]) hstart hdec, ?_, Or.inl ⟨?_, ?_⟩⟩⟩
    · simp [exec, State.next]; omega
    · simp [exec, State.next, ht1.status]
    · exact ⟨A, ht1.len, (all_ok_iff A cs).mp hall⟩
    · simp [exec, State.next, setReg]
  | false =>
    simp only [hall, Bool.false_eq_true, ite_false] at ht1
    obtain ⟨v, hv0, hv1, hvs⟩ : ∃ v, Big (.op (.const 11 0)) (Lang.tick t 1) v ∧
        Is x A P' 0 0 v ∧ v.steps = t.steps + 2 := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13⟩ := ht1
      refine ⟨_, Big.op _ _ ?_, ?_, ?_⟩
      · simp_all [exec, State.next, State.cells?, setReg]
      · constructor <;> simp_all [exec, State.next, State.cells?, setReg]
      all_goals simp_all [exec, State.next, State.cells?, setReg]
    have hA := hv1.len
    obtain ⟨w, B, K', hw, hw1, hws, hwr⟩ :=
      bump_loop x P' 0 12 0 A v rfl hA (by simpa using hv1)
    simp only [List.replicate_zero, List.nil_append] at hwr
    rcases hwr with ⟨hK', hwrap⟩ | ⟨hK', hnext⟩
    · -- the counter wrapped: every choice failed
      subst hK'
      have hend : Big (.ite (.ne 11 2) .again .skip) w (Lang.tick w 1) :=
        Big.ite_ne_false hw1.r11 hw1.r2 rfl (Big.skip _)
      have he : Big (Stmt.block [.op (.const 11 0), .fix bumpBody, .ite (.ne 11 2) .again .skip])
          (Lang.tick t 1) (Lang.tick w 1) :=
        Big.block_cons hv0 (Big.block_cons hw (Big.block_cons hend (Big.skip _)))
      have hdec : Big decideChoice t (Lang.tick (Lang.tick w 1) 1) :=
        Big.ite_eq_false ht1.r7 ht1.r3 (by decide) he
      refine ⟨_, ?_, Or.inl ⟨BigK.block_snoc (l := [_, _, _]) hstart hdec, by simp [hw1.status],
        Or.inr ⟨?_, by simpa using hw1.r12⟩⟩⟩
      · simp; omega
      · rintro ⟨a, ha, hsat⟩
        have ha : a.length = 12 := ha
        have hok := (all_ok_iff a cs).mpr hsat
        have hlt : ofBits a < ofBits A + 1 := by
          have := ofBits_lt a; rw [ha] at this; simp at hwrap this; omega
        rw [below_succ hA hbelow hall a ha hlt] at hok
        exact Bool.false_ne_true hok
    · -- the next choice
      have hend : BigK (.ite (.ne 11 2) .again .skip) w (Lang.tick (Lang.tick w 1) 1) true :=
        BigK.ite_ne_true (e := .skip) hw1.r11 hw1.r2 (by omega) (BigK.again _ (by simp [hw1.status]))
      have he : BigK (Stmt.block [.op (.const 11 0), .fix bumpBody, .ite (.ne 11 2) .again .skip])
          (Lang.tick t 1) (Lang.tick (Lang.tick w 1) 1) true :=
        BigK.block_snoc (l := [_, _]) (Big.block_cons hv0 (Big.block_cons hw (Big.skip _))) hend
      have hdec : BigK decideChoice t (Lang.tick (Lang.tick w 1) 1) true :=
        BigK.ite_eq_false ht1.r7 ht1.r3 (by decide) he
      refine ⟨_, ?_, Or.inr ⟨BigK.block_snoc (l := [_, _, _]) hstart hdec, B,
        ⟨⟨P', 0, K', (hw1.tick 1).tick 1⟩, hrow, ?_⟩, hnext⟩⟩
      · simp; omega
      · intro a ha hlt
        rw [hnext] at hlt
        exact below_succ hA hbelow hall a ha hlt

/-- `search` tries the choices from `A` on; `n` counts the choices after `A`. -/
theorem search_loop (x : List Bool) (cs : List Clause) (hv : Valid cs) :
    ∀ n A s, AtSearch x cs A s → 4095 - ofBits A = n →
      ∃ t, Big (.fix searchBody) s t ∧ t.status = .running ∧ Answered cs t ∧
        t.steps ≤ s.steps + (104 * cs.length + 85) * (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro A s hs hn
    obtain ⟨u, hus, hu | ⟨-, B, hB, hBA⟩⟩ := search_round hv hs
    · exact ⟨u, Big.fix_done hu.1, hu.2.1, hu.2.2, by omega⟩
    · obtain ⟨P, S, K, hB'⟩ := hB.is
      have := ofBits_lt B; rw [hB'.len] at this; simp at this; omega
  | succ n ih =>
    intro A s hs hn
    obtain ⟨u, hus, hu | ⟨hu, B, hB, hBA⟩⟩ := search_round hv hs
    · exact ⟨u, Big.fix_done hu.1, hu.2.1, hu.2.2, by rw [Nat.mul_succ]; omega⟩
    · obtain ⟨t, ht, ht1, ht2, hts⟩ := ih B u hB (by omega)
      exact ⟨t, Big.fix_again hu ht, ht1, ht2, by rw [Nat.mul_succ _ (n + 1)]; omega⟩

/-- The state after the program's twelve definitions and making the counter:
`search` is about to check the choice where every unknown is false. -/
theorem setup (cs : List Clause) :
    ∃ s, Big (Stmt.block (defs ++ [.op (.mkvec 5 2)])) (init cs) s ∧
      AtSearch (cs.flatMap Clause.bits) cs (List.replicate 12 false) s ∧ s.steps = 37 := by
  refine ⟨?s, ?big, ⟨⟨0, 0, 0, ?is⟩, rfl, ?below⟩, ?st⟩
  case big =>
    simp only [defs, List.cons_append, List.nil_append]
    sat_big <;> simp [init, rowInit, State.init, rowRegs, exec, State.next, State.cells?, setReg]
  case is =>
    constructor <;> simp [init, rowInit, State.init, rowRegs, exec, State.next, State.cells?, setReg]
  case below =>
    intro a _ h
    rw [show ofBits (List.replicate 12 false) = 0 by decide] at h
    omega
  case st => simp [init, rowInit, State.init, rowRegs, exec, State.next, State.cells?, setReg]

/-- The reference program answers every list of `m` conditions in at most
`425984 m + 348199` steps: at most `104 m + 85` for each of the 4096 choices. -/
theorem reference_spec (cs : List Clause) (hv : Valid cs) :
    ∃ f, (run reference.code f (init cs)).status = .halted ∧
      (run reference.code f (init cs)).steps ≤ 425984 * cs.length + 348199 ∧
      Correct cs (run reference.code f (init cs)) := by
  obtain ⟨s, hs, hs1, hss⟩ := setup cs
  obtain ⟨t, ht, ht1, ht2, hts⟩ := search_loop _ cs hv 4095 _ s hs1 (by rw [show ofBits (List.replicate 12 false) = 0 by decide])
  have hb : Big reference.main (init cs) (exec (Op.copy 0 12).instr t) := by
    rw [reference_main, show defs ++ [Stmt.op (.mkvec 5 2), .fix searchBody] =
      (defs ++ [.op (.mkvec 5 2)]) ++ [.fix searchBody] by simp]
    exact Big.seq (Big.block_append hs (Big.block_cons ht (Big.skip _)))
      (Big.op _ _ (by simp [exec, State.next, ht1]))
  obtain ⟨f, hf, hfs, hfr, -, -⟩ := Program.run hb rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    have h1 : (exec (Op.copy 0 12).instr t).steps = t.steps + 1 := by simp [exec, State.next]
    omega
  · have h0 : (run reference.code f (init cs)).regs 0 = t.regs 12 := by
      simp [hfr, exec, State.next, setReg]
    rcases ht2 with ⟨hF, h12⟩ | ⟨hF, h12⟩
    · exact answers_of_true hF (by rw [h0, h12])
    · exact answers_of_false hF (by rw [h0, h12])

end BetterBound.Problems.ThreeSat
