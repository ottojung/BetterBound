import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Problems.GridProduct.Task

set_option linter.unusedSimpArgs false

/-!
# The reference program for `grid-product`

The plain way, cell by cell. The program counts the leading 1s to learn the
size `k`, makes the answer vector of `k · k` cells, all 0, and then for each row
`i` and column `j` goes along row `i` of the first grid and column `j` of the
second: a bit `acc` starts at 0 and flips each time both grids have a 1. It
writes `acc` into the answer and moves on. Positions are running counters, so
moving one row down the second grid means adding `k`, which on this machine is
`k` steps of `+ 1`. That makes the program take about `4 k⁴` steps. This file
uses only Lean's core library.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `row`, the input; 1 `k`, the size; 2 `one`, always 1;
3 `x` and 4 `y`, bits read; 5 `acc`; 6 `t`, the counter of `add-k`; 7 `i`, the
row; 8 `j`, the column; 9 `l`, the position along the row and down the column;
10 `pa` and 11 `pb`, positions in the input of the current bits of the first and
second grid; 12 `rowa`, the start of row `i` of the first grid; 13 `colb`, the
start of column `j` of the second grid; 14 `sb`, the start of the second grid;
15 `kk`, `k · k`; 16 `out`, the position in the answer; 17 `answer`.
-/

namespace BetterBound.Problems.GridProduct

open BetterBound BetterBound.Lang BetterBound.Scheme

/-! ## General facts

Facts about lists and whole numbers that do not depend on this program. -/

/-- The cell at `k + 1 + m` of a row that starts with `k` 1s and a 0. -/
theorem getElem?_after_size (k m : Nat) (c : List Bool) :
    (List.replicate k true ++ false :: c)[k + 1 + m]? = c[m]? := by
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_replicate, show k + 1 + m - k = m + 1 by omega,
    List.getElem?_cons_succ]

theorem getElem?_size (k : Nat) (c : List Bool) :
    (List.replicate k true ++ false :: c)[k]? = some false := by
  rw [List.getElem?_append_right (by simp)]
  simp

theorem getElem?_before_size {k m : Nat} (c : List Bool) (h : m < k) :
    (List.replicate k true ++ false :: c)[m]? = some true := by
  rw [List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem getElem?_append_getD_left {a b : List Bool} {m : Nat} (h : m < a.length) :
    (a ++ b)[m]? = some (a.getD m false) := by
  rw [List.getElem?_append_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem getElem?_append_getD_right {a b : List Bool} {m : Nat} (h : m < b.length) :
    (a ++ b)[a.length + m]? = some (b.getD m false) := by
  rw [List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD,
    show a.length + m - a.length = m by omega, List.getElem?_eq_getElem h]
  rfl

theorem parity_append (xs ys : List Bool) : parity (xs ++ ys) = xor (parity xs) (parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp [parity, ih, Bool.xor_assoc]

theorem parity_range_succ (f : Nat → Bool) (l : Nat) :
    parity ((List.range (l + 1)).map f) = xor (parity ((List.range l).map f)) (f l) := by
  rw [List.range_succ, List.map_append, parity_append]
  simp [parity]

/-- The first `o` cells of `P`, then 0s up to `P`'s length. -/
def pfx (P : List Bool) (o : Nat) : List Bool := P.take o ++ List.replicate (P.length - o) false

theorem length_pfx (P : List Bool) (o : Nat) (h : o ≤ P.length) : (pfx P o).length = P.length := by
  simp [pfx]; omega

theorem pfx_zero (P : List Bool) : pfx P 0 = List.replicate P.length false := by simp [pfx]

theorem pfx_length (P : List Bool) : pfx P P.length = P := by simp [pfx]

theorem pfx_set (P : List Bool) (o : Nat) (h : o < P.length) (c : Bool) (hc : P[o]? = some c) :
    (pfx P o).set o c = pfx P (o + 1) := by
  apply List.ext_getElem
  · simp [pfx]; omega
  · intro n h1 h2
    simp only [pfx, List.getElem_set, List.getElem_append, List.length_take,
      List.getElem_take, List.getElem_replicate]
    rw [List.getElem?_eq_getElem h] at hc
    simp only [Option.some.injEq] at hc
    by_cases hn : o = n
    · subst hn; simp [hc]; omega
    · simp only [hn, ite_false]
      split <;> split <;> first | rfl | omega

theorem bound_mul {i j k : Nat} (hi : i < k) (hj : j < k) : i * k + j < k * k := by
  have : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at this; omega

/-! ## Whole numbers in the proofs

Every number in this program is the cast of a natural number. These rules keep
casts outside, as `↑(a + 1)`, as `SortBytes/Swaps.lean` explains. -/

theorem pull_add_one (a : Nat) : (a : Int) + 1 = ((a + 1 : Nat) : Int) := by omega
theorem pull_ite (c : Prop) [Decidable c] :
    (if c then (1 : Int) else 0) = ((if c then 1 else 0 : Nat) : Int) := by
  split <;> rfl
theorem natCast_eq_one (n : Nat) : (n : Int) = 1 ↔ n = 1 := by omega

attribute [-simp] Int.natCast_add Int.natCast_mul
attribute [local simp] Int.natCast_nonneg pull_add_one pull_ite natCast_eq_one

/-! ## The program -/

/-- The reference program: the product cell by cell, with running counters. -/
def reference : Scheme.Program := scheme! "
(define (grid-product row)
  (define k 0)
  (define one 1)
  (define x 0)
  (define y 0)
  (define acc 0)
  (define t 0)
  (define i 0)
  (define j 0)
  (define l 0)
  (define pa 0)
  (define pb 0)
  (define rowa 0)
  (define colb 0)
  (define sb 0)
  (define kk 0)
  (define out 0)
  (define answer 0)
  ; k := the number of 1s before the first 0
  (define (count)
    (set! x (vector-ref row k))
    (if (= x one)
        (begin
          (set! k (+ k 1))
          (count))))
  ; pb := pb + k, one step at a time, counting with t from where it is to k
  (define (add-k)
    (if (not (= t k))
        (begin
          (set! pb (+ pb 1))
          (set! t (+ t 1))
          (add-k))))
  ; kk := kk + k and sb := sb + k, k times
  (define (square)
    (if (not (= i k))
        (begin
          (set! pb kk)
          (set! t 0)
          (add-k)
          (set! kk pb)
          (set! pb sb)
          (set! t 0)
          (add-k)
          (set! sb pb)
          (set! i (+ i 1))
          (square))))
  ; along row i of the first grid and down column j of the second: flip acc
  ; each time both bits are 1
  (define (dot)
    (if (not (= l k))
        (begin
          (set! x (vector-ref row pa))
          (set! y (vector-ref row pb))
          (if (= x one)
              (if (= y one)
                  (if (= acc one)
                      (set! acc 0)
                      (set! acc 1))))
          (set! pa (+ pa 1))
          (set! t 0)
          (add-k)
          (set! l (+ l 1))
          (dot))))
  ; each column j of row i of the answer
  (define (cols)
    (if (not (= j k))
        (begin
          (set! acc 0)
          (set! l 0)
          (set! pa rowa)
          (set! pb colb)
          (dot)
          (vector-set! answer out acc)
          (set! out (+ out 1))
          (set! colb (+ colb 1))
          (set! j (+ j 1))
          (cols))))
  ; each row i of the answer
  (define (rows)
    (if (not (= i k))
        (begin
          (set! j 0)
          (set! colb sb)
          (cols)
          (set! pb rowa)
          (set! t 0)
          (add-k)
          (set! rowa pb)
          (set! i (+ i 1))
          (rows))))
  (count)
  (set! sb (+ k 1))
  (set! rowa sb)
  (square)
  (set! answer (make-vector kk 0))
  (set! i 0)
  (rows)
  answer)"

/-! ## What it translates to -/

/-- `add-k`. -/
def addK : Stmt := .fix (.ite (.ne 6 1) (.seq (.op (.inc 11)) (.seq (.op (.inc 6)) .again)) .skip)

/-- `count`. -/
def count : Stmt := .fix (.seq (.op (.read 3 0 1)) (.ite (.eq 3 2) (.seq (.op (.inc 1)) .again) .skip))

/-- One round of `square`, before it calls itself. -/
def squareRound : List Stmt := [.op (.copy 11 15), .op (.const 6 0), addK, .op (.copy 15 11),
  .op (.copy 11 14), .op (.const 6 0), addK, .op (.copy 14 11), .op (.inc 7)]

/-- `square`. -/
def square : Stmt := .fix (.ite (.ne 7 1) (Stmt.block (squareRound ++ [.again])) .skip)

/-- The `if` that flips `acc` when both bits are 1. -/
def flip : Stmt :=
  .ite (.eq 3 2) (.ite (.eq 4 2) (.ite (.eq 5 2) (.op (.const 5 0)) (.op (.const 5 1))) .skip) .skip

/-- One round of `dot`, before it calls itself. -/
def dotRound : List Stmt := [.op (.read 3 0 10), .op (.read 4 0 11), flip, .op (.inc 10),
  .op (.const 6 0), addK, .op (.inc 9)]

/-- `dot`. -/
def dot : Stmt := .fix (.ite (.ne 9 1) (Stmt.block (dotRound ++ [.again])) .skip)

/-- One round of `cols`, before it calls itself. -/
def colsRound : List Stmt := [.op (.const 5 0), .op (.const 9 0), .op (.copy 10 12),
  .op (.copy 11 13), dot, .op (.write 17 16 5), .op (.inc 16), .op (.inc 13), .op (.inc 8)]

/-- `cols`. -/
def cols : Stmt := .fix (.ite (.ne 8 1) (Stmt.block (colsRound ++ [.again])) .skip)

/-- One round of `rows`, before it calls itself. -/
def rowsRound : List Stmt := [.op (.const 8 0), .op (.copy 13 14), cols, .op (.copy 11 12),
  .op (.const 6 0), addK, .op (.copy 12 11), .op (.inc 7)]

/-- `rows`. -/
def rows : Stmt := .fix (.ite (.ne 7 1) (Stmt.block (rowsRound ++ [.again])) .skip)

/-- The program's seventeen definitions. -/
def defs : List Stmt := [.op (.const 1 0), .op (.const 2 1), .op (.const 3 0), .op (.const 4 0),
  .op (.const 5 0), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 0), .op (.const 11 0), .op (.const 12 0), .op (.const 13 0),
  .op (.const 14 0), .op (.const 15 0), .op (.const 16 0), .op (.const 17 0)]

theorem reference_main : reference.main =
    .seq (Stmt.block (defs ++ [count, .seq (.op (.copy 14 1)) (.op (.inc 14)), .op (.copy 12 14),
      square, .op (.mkvec 17 15), .op (.const 7 0), rows])) (.op (.copy 0 17)) := by
  decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-! ## What the program keeps in its registers -/

/-- The values of the number variables, by name. -/
structure Vars where
  k : Nat
  acc : Nat
  t : Nat
  i : Nat
  j : Nat
  l : Nat
  pa : Nat
  pb : Nat
  rowa : Nat
  colb : Nat
  sb : Nat
  kk : Nat
  out : Nat

/-- The registers hold `v`, the vectors are `H`, and `answer` holds `A`. The bits
`x` and `y` are read just before they are used, so nothing is said of them. -/
structure Is (H : List (List Bool)) (A : Val) (v : Vars) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = H
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num (v.k : Int)
  r2 : s.regs 2 = .num 1
  r5 : s.regs 5 = .num (v.acc : Int)
  r6 : s.regs 6 = .num (v.t : Int)
  r7 : s.regs 7 = .num (v.i : Int)
  r8 : s.regs 8 = .num (v.j : Int)
  r9 : s.regs 9 = .num (v.l : Int)
  r10 : s.regs 10 = .num (v.pa : Int)
  r11 : s.regs 11 = .num (v.pb : Int)
  r12 : s.regs 12 = .num (v.rowa : Int)
  r13 : s.regs 13 = .num (v.colb : Int)
  r14 : s.regs 14 = .num (v.sb : Int)
  r15 : s.regs 15 = .num (v.kk : Int)
  r16 : s.regs 16 = .num (v.out : Int)
  r17 : s.regs 17 = A

theorem Is.tick {H : List (List Bool)} {A : Val} {v : Vars} {s : State} (h : Is H A v s)
    (n : Nat) : Is H A v (Lang.tick s n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

/-- Solve `Big c s ?t` for straight-line `c`. -/
macro "grid_big_auto" : tactic => `(tactic| (repeat' first
  | exact Big.skip _
  | (apply Big.op; simp_all [Op.instr, exec, State.next, State.cells?, setReg])
  | apply Big.block_cons
  | apply Big.seq))

/-- After straight-line code: the facts of `Is`, the steps, and any other facts. -/
macro "regs_auto" : tactic => `(tactic| (first
  | (constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg, Lang.tick])
  | simp_all [Op.instr, exec, State.next, State.cells?, setReg, Lang.tick]))

/-! ## `add-k` -/

/-- `add-k` adds to `pb` what `t` lacks of `k`, at 4 steps for each. -/
theorem addK_spec {H : List (List Bool)} {A : Val} : ∀ (d : Nat) (v : Vars) (s : State),
    Is H A v s → v.t + d = v.k →
    ∃ u, Big addK s u ∧ Is H A { v with pb := v.pb + d, t := v.k } u ∧
      u.steps = s.steps + 4 * d + 1 := by
  intro d
  induction d with
  | zero =>
    intro v s hs hd
    refine ⟨Lang.tick s 1, Big.fix_done (Big.ite_ne_false hs.r6 hs.r1 (by omega) (Big.skip _)),
      ?_, by simp⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
    constructor <;> simp_all [Lang.tick]
  | succ d ih =>
    intro v s hs hd
    have hs1 := hs.tick 1
    obtain ⟨u, hu, hu6, hui, hus⟩ : ∃ u, Big (.op (.inc 11)) (Lang.tick s 1) u ∧
        Big (.op (.inc 6)) u (exec (Op.inc 6).instr u) ∧
        Is H A { v with pb := v.pb + 1, t := v.t + 1 } (exec (Op.inc 6).instr u) ∧
        (exec (Op.inc 6).instr u).steps = s.steps + 3 := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs1
      refine ⟨_, Big.op _ _ ?_, Big.op _ _ ?_, ?_, ?_⟩
      all_goals first
        | (constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg, Lang.tick])
        | simp_all [Op.instr, exec, State.next, State.cells?, setReg, Lang.tick]
    have hbody : BigK (.ite (.ne 6 1) (.seq (.op (.inc 11)) (.seq (.op (.inc 6)) .again)) .skip) s
        (Lang.tick (exec (Op.inc 6).instr u) 1) true :=
      BigK.ite_ne_true hs.r6 hs.r1 (by omega)
        (BigK.seq hu (BigK.seq hu6 (BigK.again _ hui.status)))
    obtain ⟨t, ht, ht1, hts⟩ := ih _ _ (hui.tick 1) (by simp; omega)
    refine ⟨t, Big.fix_again hbody ht, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := ht1
      constructor <;> simp_all <;> omega
    · simp only [Lang.tick_steps] at hts; omega

/-! ## `count` -/

/-- `count` moves `k` on to the first 0 of the input, at 4 steps for each 1. -/
theorem count_spec {K : Nat} {c : List Bool} {A : Val} : ∀ (d : Nat) (v : Vars) (s : State),
    Is [List.replicate K true ++ false :: c] A v s → v.k + d = K →
    ∃ u, Big count s u ∧ Is [List.replicate K true ++ false :: c] A { v with k := K } u ∧
      u.steps = s.steps + 4 * d + 3 := by
  intro d
  induction d with
  | zero =>
    intro v s hs hd
    have hx := getElem?_size K c
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
    have hr : Big (.op (.read 3 0 1)) s (exec (Op.read 3 0 1).instr s) :=
      Big.op _ _ (by simp_all [exec, State.cells?, State.next, setReg])
    have h3' : (exec (Op.read 3 0 1).instr s).regs 3 = .num 0 := by
      simp_all [exec, State.cells?, State.next, setReg]
    have h2' : (exec (Op.read 3 0 1).instr s).regs 2 = .num 1 := by
      simp_all [exec, State.cells?, State.next, setReg]
    refine ⟨_, Big.fix_done (Big.seq hr (Big.ite_eq_false h3' h2' (by decide) (Big.skip _))),
      ?_, ?_⟩
    · constructor <;> simp_all [exec, State.cells?, State.next, setReg]
    · simp_all [exec, State.cells?, State.next, setReg]
  | succ d ih =>
    intro v s hs hd
    have hx := getElem?_before_size c (show v.k < K by omega)
    have hs' := hs
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
    have hr : Big (.op (.read 3 0 1)) s (exec (Op.read 3 0 1).instr s) :=
      Big.op _ _ (by simp_all [exec, State.cells?, State.next, setReg])
    have h3' : (exec (Op.read 3 0 1).instr s).regs 3 = .num 1 := by
      simp_all [exec, State.cells?, State.next, setReg]
    have h2' : (exec (Op.read 3 0 1).instr s).regs 2 = .num 1 := by
      simp_all [exec, State.cells?, State.next, setReg]
    let u := exec (Op.inc 1).instr (Lang.tick (exec (Op.read 3 0 1).instr s) 1)
    have hi : Big (.op (.inc 1)) (Lang.tick (exec (Op.read 3 0 1).instr s) 1) u :=
      Big.op _ _ (by simp_all [exec, State.cells?, State.next, setReg, Lang.tick])
    have hu : Is [List.replicate K true ++ false :: c] A { v with k := v.k + 1 } u := by
      constructor <;> simp_all [u, exec, State.cells?, State.next, setReg, Lang.tick]
    have hus : u.steps = s.steps + 3 := by simp_all [u, exec, State.cells?, State.next, setReg]
    have hbody : BigK (.seq (.op (.read 3 0 1)) (.ite (.eq 3 2) (.seq (.op (.inc 1)) .again) .skip))
        s (Lang.tick u 1) true :=
      BigK.seq hr (BigK.ite_eq_true h3' h2' rfl (BigK.seq hi (BigK.again _ hu.status)))
    obtain ⟨t, ht, ht1, hts⟩ := ih _ _ (hu.tick 1) (by simp; omega)
    refine ⟨t, Big.fix_again hbody ht, ht1, ?_⟩
    simp only [Lang.tick_steps] at hts; omega

/-! ## `square` -/

/-- One round of `square`: `kk` and `sb` grow by `k`. -/
theorem square_round {H : List (List Bool)} {A : Val} (v : Vars) (s : State) (hs : Is H A v s) :
    ∃ u w, Big (Stmt.block squareRound) s u ∧ Is H A w u ∧ w.k = v.k ∧ w.i = v.i + 1 ∧
      w.kk = v.kk + v.k ∧ w.sb = v.sb + v.k ∧ w.rowa = v.rowa ∧ w.out = v.out ∧
      u.steps = s.steps + 8 * v.k + 9 := by
  obtain ⟨u1, hu1, hi1, hs1⟩ : ∃ u, Big (Stmt.block [.op (.copy 11 15), .op (.const 6 0)]) s u ∧
      Is H A { v with pb := v.kk, t := 0 } u ∧ u.steps = s.steps + 2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
    refine ⟨?t0, ?big0, ?_⟩
    case big0 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  obtain ⟨u2, hu2, hi2, hs2⟩ := addK_spec v.k _ _ hi1 (by simp)
  obtain ⟨u3, hu3, hi3, hs3⟩ : ∃ u, Big (Stmt.block [.op (.copy 15 11), .op (.copy 11 14),
      .op (.const 6 0)]) u2 u ∧
      Is H A { v with pb := v.sb, t := 0, kk := v.kk + v.k } u ∧ u.steps = u2.steps + 3 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hi2
    refine ⟨?t1, ?big1, ?_⟩
    case big1 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  obtain ⟨u4, hu4, hi4, hs4⟩ := addK_spec v.k _ _ hi3 (by simp)
  obtain ⟨u5, hu5, hi5, hs5⟩ : ∃ u, Big (Stmt.block [.op (.copy 14 11), .op (.inc 7)]) u4 u ∧
      Is H A { v with pb := v.sb + v.k, t := v.k, kk := v.kk + v.k, sb := v.sb + v.k, i := v.i + 1 }
        u ∧ u.steps = u4.steps + 2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hi4
    refine ⟨?t2, ?big2, ?_⟩
    case big2 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  refine ⟨u5, _, Big.block_append (l₁ := [_, _]) hu1 (Big.block_cons hu2
    (Big.block_append (l₁ := [_, _, _]) hu3 (Big.block_cons hu4 hu5))), hi5,
    rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩

/-- `square` runs its round `d` times, until `i` reaches `k`. -/
theorem square_spec {H : List (List Bool)} {A : Val} : ∀ (d : Nat) (v : Vars) (s : State),
    Is H A v s → v.i + d = v.k →
    ∃ u w, Big square s u ∧ Is H A w u ∧ w.k = v.k ∧ w.i = v.k ∧ w.kk = v.kk + d * v.k ∧
      w.sb = v.sb + d * v.k ∧ w.rowa = v.rowa ∧ w.out = v.out ∧
      u.steps = s.steps + d * (8 * v.k + 11) + 1 := by
  intro d
  induction d with
  | zero =>
    intro v s hs hd
    exact ⟨Lang.tick s 1, v, Big.fix_done (Big.ite_ne_false hs.r7 hs.r1 (by omega) (Big.skip _)),
      hs.tick 1, rfl, by omega, by simp, by simp, rfl, rfl, by simp⟩
  | succ d ih =>
    intro v s hs hd
    obtain ⟨u, w, hu, hw, e1, e2, e3, e4, e5, e6, hus⟩ := square_round v _ (hs.tick 1)
    have hbody : BigK (.ite (.ne 7 1) (Stmt.block (squareRound ++ [.again])) .skip) s
        (Lang.tick u 1) true :=
      BigK.ite_ne_true hs.r7 hs.r1 (by omega) (BigK.block_snoc hu (BigK.again _ hw.status))
    obtain ⟨t, w', ht, hw', f1, f2, f3, f4, f5, f6, hts⟩ := ih w _ (hw.tick 1) (by omega)
    refine ⟨t, w', Big.fix_again hbody ht, hw', by omega, by omega, ?_, ?_, by omega, by omega, ?_⟩
    · rw [f3, e3, e1, Nat.succ_mul]; omega
    · rw [f4, e4, e1, Nat.succ_mul]; omega
    · rw [e1] at hts; simp only [Lang.tick_steps] at hts hus
      rw [Nat.succ_mul]; omega

/-! ## Flipping `acc` -/

/-- `0` or `1`, for a bit. -/
def bitN (c : Bool) : Nat := if c then 1 else 0

@[simp] theorem bitN_true : bitN true = 1 := rfl
@[simp] theorem bitN_false : bitN false = 0 := rfl
@[simp] theorem bitN_zero_or_one (c : Bool) : bitN c = 0 ∨ bitN c = 1 := by cases c <;> simp
@[simp] theorem decide_bitN_eq_one (c : Bool) : decide (bitN c = 1) = c := by cases c <;> rfl

/-- The `if` of `dot` flips `acc` when both bits read are 1. -/
theorem flip_spec {H : List (List Bool)} {A : Val} (v : Vars) (s : State) (hs : Is H A v s)
    (p q c : Bool) (h3 : s.regs 3 = .num (bitN p : Int)) (h4 : s.regs 4 = .num (bitN q : Int))
    (hc : v.acc = bitN c) :
    ∃ u, Big flip s u ∧ Is H A { v with acc := bitN (xor c (p && q)) } u ∧
      u.steps ≤ s.steps + 5 := by
  have hs' := hs
  obtain ⟨h1, h2, h3', h4', h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
  cases p with
  | false =>
    refine ⟨_, Big.ite_eq_false h3 h5 (by simp) (Big.skip _), ?_, by simp⟩
    cases c <;> (constructor <;> simp_all [Lang.tick])
  | true =>
    cases q with
    | false =>
      refine ⟨_, Big.ite_eq_true h3 h5 (by simp)
        (Big.ite_eq_false (by simpa using h4) (by simpa using h5) (by simp) (Big.skip _)), ?_,
        by simp⟩
      cases c <;> (constructor <;> simp_all [Lang.tick])
    | true =>
      cases c with
      | true =>
        refine ⟨_, Big.ite_eq_true h3 h5 (by simp) (Big.ite_eq_true (by simpa using h4)
          (by simpa using h5) (by simp) (Big.ite_eq_true (m := 1) (n := 1)
            (by simp [h6, hc]) (by simpa using h5) rfl
            (Big.op (.const 5 0) _ (by simp [exec, State.next, h1])))), ?_, ?_⟩
        · constructor <;> simp_all [Lang.tick, exec, State.next, setReg, Op.instr]
        · simp [exec, State.next, Op.instr]
      | false =>
        refine ⟨_, Big.ite_eq_true h3 h5 (by simp) (Big.ite_eq_true (by simpa using h4)
          (by simpa using h5) (by simp) (Big.ite_eq_false (m := 0) (n := 1)
            (by simp [h6, hc]) (by simpa using h5) (by decide)
            (Big.op (.const 5 1) _ (by simp [exec, State.next, h1])))), ?_, ?_⟩
        · constructor <;> simp_all [Lang.tick, exec, State.next, setReg, Op.instr]
        · simp [exec, State.next, Op.instr]

/-! ## The input and the product, cell by cell -/

/-- The row the program gets. -/
def input (k : Nat) (a b : List Bool) : List Bool := List.replicate k true ++ false :: (a ++ b)

/-- Whether both grids have a 1 at step `l` of cell `i`, `j` of the product. -/
def term (k : Nat) (a b : List Bool) (i j l : Nat) : Bool := cell k a i l && cell k b l j

theorem input_a {k : Nat} {a b : List Bool} (ha : a.length = k * k) {i l : Nat} (hi : i < k)
    (hl : l < k) : (input k a b)[k + 1 + (i * k + l)]? = some (cell k a i l) := by
  rw [input, getElem?_after_size, getElem?_append_getD_left (by rw [ha]; exact bound_mul hi hl)]
  rfl

theorem input_b {k : Nat} {a b : List Bool} (ha : a.length = k * k) (hb : b.length = k * k)
    {j l : Nat} (hj : j < k) (hl : l < k) :
    (input k a b)[k + 1 + (k * k + (l * k + j))]? = some (cell k b l j) := by
  rw [input, getElem?_after_size, ← ha,
    getElem?_append_getD_right (by rw [hb]; exact bound_mul hl hj)]
  rfl

theorem length_product (k : Nat) (a b : List Bool) : (product k a b).length = k * k := by
  simp [product]

theorem product_get {k : Nat} {a b : List Bool} {i j : Nat} (hi : i < k) (hj : j < k) :
    (product k a b)[i * k + j]? = some (parity ((List.range k).map (term k a b i j))) := by
  have hk : 0 < k := by omega
  have hd : (i * k + j) / k = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hm : (i * k + j) % k = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [product, List.getElem?_map, List.getElem?_range (bound_mul hi hj), Option.map_some,
    hd, hm]
  rfl

/-! ## `dot` -/

/-- What `dot` does not change. -/
def DotKeeps (v w : Vars) : Prop :=
  w.k = v.k ∧ w.i = v.i ∧ w.j = v.j ∧ w.rowa = v.rowa ∧ w.colb = v.colb ∧ w.sb = v.sb ∧
    w.kk = v.kk ∧ w.out = v.out

section
variable {k : Nat} {a b : List Bool} (ha : a.length = k * k) (hb : b.length = k * k)
include ha hb

/-- One round of `dot`, at step `l` of cell `i`, `j`. -/
theorem dot_round {ans : List Bool} {i j : Nat} (hi : i < k) (hj : j < k) (v : Vars) (s : State)
    (hs : Is [input k a b, ans] (.vec 1) v s) (hk : v.k = k) (hl : v.l < k)
    (hpa : v.pa = k + 1 + (i * k + v.l)) (hpb : v.pb = k + 1 + (k * k + (v.l * k + j)))
    (hacc : v.acc = bitN (parity ((List.range v.l).map (term k a b i j)))) :
    ∃ u w, Big (Stmt.block dotRound) s u ∧ Is [input k a b, ans] (.vec 1) w u ∧ DotKeeps v w ∧
      w.l = v.l + 1 ∧ w.pa = v.pa + 1 ∧ w.pb = v.pb + k ∧
      w.acc = bitN (parity ((List.range (v.l + 1)).map (term k a b i j))) ∧
      u.steps ≤ s.steps + 4 * k + 11 := by
  have hxa : (input k a b)[v.pa]? = some (cell k a i v.l) := by rw [hpa]; exact input_a ha hi hl
  have hxb : (input k a b)[v.pb]? = some (cell k b v.l j) := by
    rw [hpb]; exact input_b ha hb hj hl
  obtain ⟨u1, hu1, hi1, h3, h4, hs1⟩ : ∃ u,
      Big (Stmt.block [.op (.read 3 0 10), .op (.read 4 0 11)]) s u ∧
      Is [input k a b, ans] (.vec 1) v u ∧ u.regs 3 = .num (bitN (cell k a i v.l) : Int) ∧
      u.regs 4 = .num (bitN (cell k b v.l j) : Int) ∧ u.steps = s.steps + 2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
    refine ⟨?t0, ?big0, ?_⟩
    case big0 => grid_big_auto
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    all_goals simp_all [Op.instr, exec, State.next, State.cells?, setReg, bitN]
  obtain ⟨u2, hu2, hi2, hs2⟩ := flip_spec v u1 hi1 _ _ _ h3 h4 hacc
  obtain ⟨u3, hu3, hi3, hs3⟩ : ∃ u, Big (Stmt.block [.op (.inc 10), .op (.const 6 0)]) u2 u ∧
      Is [input k a b, ans] (.vec 1)
        { v with acc := bitN (xor (parity ((List.range v.l).map (term k a b i j)))
          (cell k a i v.l && cell k b v.l j)), pa := v.pa + 1, t := 0 } u ∧
      u.steps = u2.steps + 2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hi2
    refine ⟨?t1, ?big1, ?_⟩
    case big1 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  obtain ⟨u4, hu4, hi4, hs4⟩ := addK_spec v.k _ _ hi3 (by simp)
  obtain ⟨u5, hu5, hi5, hs5⟩ : ∃ u, Big (Stmt.block [.op (.inc 9)]) u4 u ∧
      Is [input k a b, ans] (.vec 1)
        { v with l := v.l + 1, acc := bitN (xor (parity ((List.range v.l).map (term k a b i j)))
          (cell k a i v.l && cell k b v.l j)), pa := v.pa + 1, t := v.k, pb := v.pb + v.k } u ∧
      u.steps = u4.steps + 1 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hi4
    refine ⟨?t2, ?big2, ?_⟩
    case big2 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  refine ⟨u5, _, Big.block_append (l₁ := [_, _]) hu1 (Big.block_cons hu2
    (Big.block_append (l₁ := [_, _]) hu3 (Big.block_cons hu4 hu5))), hi5, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp [DotKeeps]
  · simp [hk]
  · simp only [parity_range_succ, term]
  · omega

/-- `dot` goes along row `i` and down column `j`, from step `l` to `k`, and leaves in
`acc` whether an odd number of steps have two 1s. -/
theorem dot_spec {ans : List Bool} {i j : Nat} (hi : i < k) (hj : j < k) :
    ∀ (d : Nat) (v : Vars) (s : State), Is [input k a b, ans] (.vec 1) v s → v.k = k →
      v.l + d = k → v.pa = k + 1 + (i * k + v.l) → v.pb = k + 1 + (k * k + (v.l * k + j)) →
      v.acc = bitN (parity ((List.range v.l).map (term k a b i j))) →
      ∃ u w, Big dot s u ∧ Is [input k a b, ans] (.vec 1) w u ∧ DotKeeps v w ∧
        w.acc = bitN (parity ((List.range k).map (term k a b i j))) ∧
        u.steps ≤ s.steps + d * (4 * k + 13) + 1 := by
  intro d
  induction d with
  | zero =>
    intro v s hs hk hd hpa hpb hacc
    refine ⟨Lang.tick s 1, v, Big.fix_done (Big.ite_ne_false hs.r9 hs.r1 (by omega) (Big.skip _)),
      hs.tick 1, by simp [DotKeeps], ?_, by simp⟩
    rw [hacc, show v.l = k by omega]
  | succ d ih =>
    intro v s hs hk hd hpa hpb hacc
    obtain ⟨u, w, hu, hw, hkw, e1, e2, e3, e4, hus⟩ :=
      dot_round ha hb hi hj v _ (hs.tick 1) hk (by omega) hpa hpb hacc
    have hbody : BigK (.ite (.ne 9 1) (Stmt.block (dotRound ++ [.again])) .skip) s
        (Lang.tick u 1) true :=
      BigK.ite_ne_true hs.r9 hs.r1 (by omega) (BigK.block_snoc hu (BigK.again _ hw.status))
    obtain ⟨hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8⟩ := hkw
    obtain ⟨t, w', ht, hw', hkw', f1, hts⟩ := ih w _ (hw.tick 1) (by omega) (by omega)
      (by omega) (by rw [e3, e1, hpb, Nat.succ_mul]; omega) (by rw [e4, e1])
    refine ⟨t, w', Big.fix_again hbody ht, hw', ?_, f1, ?_⟩
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hkw'
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · simp only [Lang.tick_steps] at hts hus
      rw [Nat.succ_mul]; omega

/-! ## `cols` -/

/-- One round of `cols`: cell `i`, `j` of the product goes into the answer. -/
theorem cols_round {i : Nat} (hi : i < k) (v : Vars) (s : State)
    (hs : Is [input k a b, pfx (product k a b) (i * k + v.j)] (.vec 1) v s) (hk : v.k = k)
    (hj : v.j < k) (hrowa : v.rowa = k + 1 + i * k) (hcolb : v.colb = k + 1 + (k * k + v.j))
    (hout : v.out = i * k + v.j) :
    ∃ u w, Big (Stmt.block colsRound) s u ∧
      Is [input k a b, pfx (product k a b) (i * k + (v.j + 1))] (.vec 1) w u ∧
      w.k = v.k ∧ w.i = v.i ∧ w.j = v.j + 1 ∧ w.rowa = v.rowa ∧ w.colb = v.colb + 1 ∧
      w.out = v.out + 1 ∧ w.sb = v.sb ∧ w.kk = v.kk ∧
      u.steps ≤ s.steps + k * (4 * k + 13) + 9 := by
  obtain ⟨u1, hu1, hi1, hs1⟩ : ∃ u, Big (Stmt.block [.op (.const 5 0), .op (.const 9 0),
      .op (.copy 10 12), .op (.copy 11 13)]) s u ∧
      Is [input k a b, pfx (product k a b) (i * k + v.j)] (.vec 1)
        { v with acc := 0, l := 0, pa := v.rowa, pb := v.colb } u ∧ u.steps = s.steps + 4 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
    refine ⟨?t0, ?big0, ?_⟩
    case big0 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  obtain ⟨u2, w2, hu2, hi2, hkw, hacc, hs2⟩ := dot_spec ha hb hi hj k _ _ hi1 hk (by simp)
    (by simp [hrowa]) (by simp [hcolb]) (by simp [parity])
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hkw
  simp only at g1 g2 g3 g4 g5 g6 g7 g8
  have hP := product_get (a := a) (b := b) hi hj
  have hlt : i * k + v.j < (product k a b).length := by
    rw [length_product]; exact bound_mul hi hj
  have hset := pfx_set (product k a b) _ hlt _ hP
  rw [show i * k + v.j + 1 = i * k + (v.j + 1) by omega] at hset
  have hlen : (pfx (product k a b) (i * k + v.j)).length = k * k := by
    rw [length_pfx _ _ (by omega), length_product]
  have hw2out : w2.out < (pfx (product k a b) (i * k + v.j)).length := by
    rw [hlen, g8, hout]; exact bound_mul hi hj
  have hw2o : w2.out = i * k + v.j := by rw [g8, hout]
  obtain ⟨u3, hu3, hi3, hs3⟩ : ∃ u, Big (Stmt.block [.op (.write 17 16 5), .op (.inc 16),
      .op (.inc 13), .op (.inc 8)]) u2 u ∧
      Is [input k a b, pfx (product k a b) (i * k + (v.j + 1))] (.vec 1)
        { w2 with out := w2.out + 1, colb := w2.colb + 1, j := w2.j + 1 } u ∧
      u.steps = u2.steps + 4 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hi2
    refine ⟨?t1, ?big1, ?_⟩
    case big1 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  refine ⟨u3, _, Big.block_append (l₁ := [_, _, _, _]) hu1 (Big.block_cons hu2 hu3), hi3,
    by simp [g1], by simp [g2], by simp [g3], by simp [g4], by simp [g5], by simp [g8],
    by simp [g6], by simp [g7], ?_⟩
  omega

/-- `cols` fills row `i` of the answer, from column `j` to `k`. -/
theorem cols_spec {i : Nat} (hi : i < k) :
    ∀ (d : Nat) (v : Vars) (s : State),
      Is [input k a b, pfx (product k a b) (i * k + v.j)] (.vec 1) v s → v.k = k →
      v.j + d = k → v.rowa = k + 1 + i * k → v.colb = k + 1 + (k * k + v.j) →
      v.out = i * k + v.j →
      ∃ u w, Big cols s u ∧ Is [input k a b, pfx (product k a b) (i * k + k)] (.vec 1) w u ∧
        w.k = v.k ∧ w.i = v.i ∧ w.rowa = v.rowa ∧ w.sb = v.sb ∧ w.kk = v.kk ∧
        w.out = i * k + k ∧ u.steps ≤ s.steps + d * (k * (4 * k + 13) + 11) + 1 := by
  intro d
  induction d with
  | zero =>
    intro v s hs hk hd hrowa hcolb hout
    have hjk : v.j = k := by omega
    rw [hjk] at hs
    exact ⟨Lang.tick s 1, v, Big.fix_done (Big.ite_ne_false hs.r8 hs.r1 (by omega) (Big.skip _)),
      hs.tick 1, rfl, rfl, rfl, rfl, rfl, by omega, by simp⟩
  | succ d ih =>
    intro v s hs hk hd hrowa hcolb hout
    obtain ⟨u, w, hu, hw, e1, e2, e3, e4, e5, e6, e7, e8, hus⟩ :=
      cols_round ha hb hi v _ (hs.tick 1) hk (by omega) hrowa hcolb hout
    have hbody : BigK (.ite (.ne 8 1) (Stmt.block (colsRound ++ [.again])) .skip) s
        (Lang.tick u 1) true :=
      BigK.ite_ne_true hs.r8 hs.r1 (by omega) (BigK.block_snoc hu (BigK.again _ hw.status))
    rw [← e3] at hw
    obtain ⟨t, w', ht, hw', f1, f2, f3, f4, f5, f6, hts⟩ := ih w _ (hw.tick 1) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨t, w', Big.fix_again hbody ht, hw', by omega, by omega, by omega, by omega, by omega,
      f6, ?_⟩
    simp only [Lang.tick_steps] at hts hus
    rw [Nat.succ_mul]; omega

/-! ## `rows` -/

/-- One round of `rows`: row `i` of the answer. -/
theorem rows_round (v : Vars) (s : State)
    (hs : Is [input k a b, pfx (product k a b) (v.i * k)] (.vec 1) v s) (hk : v.k = k)
    (hi : v.i < k) (hrowa : v.rowa = k + 1 + v.i * k) (hout : v.out = v.i * k)
    (hsb : v.sb = k + 1 + k * k) :
    ∃ u w, Big (Stmt.block rowsRound) s u ∧
      Is [input k a b, pfx (product k a b) (v.i * k + k)] (.vec 1) w u ∧
      w.k = v.k ∧ w.i = v.i + 1 ∧ w.rowa = v.rowa + k ∧ w.out = v.i * k + k ∧ w.sb = v.sb ∧
      u.steps ≤ s.steps + k * (k * (4 * k + 13) + 11) + 4 * k + 8 := by
  obtain ⟨u1, hu1, hi1, hs1⟩ : ∃ u, Big (Stmt.block [.op (.const 8 0), .op (.copy 13 14)]) s u ∧
      Is [input k a b, pfx (product k a b) (v.i * k + 0)] (.vec 1)
        { v with j := 0, colb := v.sb } u ∧ u.steps = s.steps + 2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
    refine ⟨?t0, ?big0, ?_⟩
    case big0 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  obtain ⟨u2, w2, hu2, hi2, g1, g2, g3, g4, g5, g6, hs2⟩ := cols_spec ha hb (i := v.i) hi k
    { v with j := 0, colb := v.sb } u1 hi1 hk
    (by simp) (by simp [hrowa]) (by simp [hsb]) (by simp [hout])
  simp only at g1 g2 g3 g4 g5
  obtain ⟨u3, hu3, hi3, hs3⟩ : ∃ u, Big (Stmt.block [.op (.copy 11 12), .op (.const 6 0)]) u2 u ∧
      Is [input k a b, pfx (product k a b) (v.i * k + k)] (.vec 1)
        { w2 with pb := w2.rowa, t := 0 } u ∧ u.steps = u2.steps + 2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hi2
    refine ⟨?t1, ?big1, ?_⟩
    case big1 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  obtain ⟨u4, hu4, hi4, hs4⟩ := addK_spec w2.k _ _ hi3 (by simp)
  obtain ⟨u5, hu5, hi5, hs5⟩ : ∃ u, Big (Stmt.block [.op (.copy 12 11), .op (.inc 7)]) u4 u ∧
      Is [input k a b, pfx (product k a b) (v.i * k + k)] (.vec 1)
        { w2 with pb := w2.rowa + w2.k, t := w2.k, rowa := w2.rowa + w2.k, i := w2.i + 1 } u ∧
      u.steps = u4.steps + 2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hi4
    refine ⟨?t2, ?big2, ?_⟩
    case big2 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  refine ⟨u5, _, Big.block_append (l₁ := [_, _]) hu1 (Big.block_cons hu2
    (Big.block_append (l₁ := [_, _]) hu3 (Big.block_cons hu4 hu5))), hi5,
    by simp [g1], by simp [g2], by simp [g3, g1, hk], by simp [g6], by simp [g4], ?_⟩
  rw [g1] at hs4
  omega

/-- `rows` fills the answer, from row `i` to `k`. -/
theorem rows_spec :
    ∀ (d : Nat) (v : Vars) (s : State),
      Is [input k a b, pfx (product k a b) (v.i * k)] (.vec 1) v s → v.k = k →
      v.i + d = k → v.rowa = k + 1 + v.i * k → v.out = v.i * k → v.sb = k + 1 + k * k →
      ∃ u, Big rows s u ∧ u.status = .running ∧ u.heap = [input k a b, product k a b] ∧
        u.regs 17 = .vec 1 ∧
        u.steps ≤ s.steps + d * (k * (k * (4 * k + 13) + 11) + 4 * k + 10) + 1 := by
  intro d
  induction d with
  | zero =>
    intro v s hs hk hd hrowa hout hsb
    have hik : v.i * k = (product k a b).length := by
      rw [length_product, show v.i = k by omega]
    rw [hik, pfx_length] at hs
    exact ⟨Lang.tick s 1, Big.fix_done (Big.ite_ne_false hs.r7 hs.r1 (by omega) (Big.skip _)),
      hs.status, hs.heap, hs.r17, by simp⟩
  | succ d ih =>
    intro v s hs hk hd hrowa hout hsb
    obtain ⟨u, w, hu, hw, e1, e2, e3, e4, e5, hus⟩ :=
      rows_round ha hb v _ (hs.tick 1) hk (by omega) hrowa hout hsb
    have hbody : BigK (.ite (.ne 7 1) (Stmt.block (rowsRound ++ [.again])) .skip) s
        (Lang.tick u 1) true :=
      BigK.ite_ne_true hs.r7 hs.r1 (by omega) (BigK.block_snoc hu (BigK.again _ hw.status))
    have hwi : w.i * k = v.i * k + k := by rw [e2, Nat.succ_mul]
    rw [← hwi] at hw
    obtain ⟨t, ht, ht1, ht2, ht3, hts⟩ := ih w _ (hw.tick 1) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    refine ⟨t, Big.fix_again hbody ht, ht1, ht2, ht3, ?_⟩
    simp only [Lang.tick_steps] at hts hus
    rw [Nat.succ_mul]; omega

end

/-! ## The whole program -/

/-- All number variables 0, as the definitions leave them. -/
def zeros : Vars := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem init_eq (k : Nat) (a b : List Bool) : init k a b =
    { pc := 0, regs := rowRegs, heap := [input k a b], steps := 0, status := .running } := rfl

theorem steps_poly (k : Nat) :
    29 + 4 * k + k * (8 * k + 11) + 2 * (k * k) + k * (k * (k * (4 * k + 13) + 11) + 4 * k + 10) =
      4 * k ^ 4 + 13 * k ^ 3 + 25 * k ^ 2 + 25 * k + 29 := by
  grind

/-- The reference program multiplies every pair of grids of size `k` in at most
`4 k⁴ + 13 k³ + 25 k² + 25 k + 29` steps. -/
theorem reference_spec (k : Nat) (a b : List Bool) (ha : a.length = k * k)
    (hb : b.length = k * k) :
    ∃ f, (run reference.code f (init k a b)).status = .halted ∧
      (run reference.code f (init k a b)).steps ≤
        4 * k ^ 4 + 13 * k ^ 3 + 25 * k ^ 2 + 25 * k + 29 ∧
      Correct k a b (run reference.code f (init k a b)) := by
  -- the seventeen definitions
  obtain ⟨s0, h0, hi0, hs0⟩ : ∃ u, Big (Stmt.block defs) (init k a b) u ∧
      Is [input k a b] (.num 0) zeros u ∧ u.steps = 17 := by
    rw [init_eq]
    refine ⟨?t0, ?big0, ?_⟩
    case big0 =>
      simp only [defs]
      repeat' first
        | exact Big.skip _
        | (apply Big.op; simp [Op.instr, exec, State.next, State.cells?, setReg, rowRegs])
        | apply Big.block_cons
    constructor
    · constructor <;> simp [Op.instr, exec, State.next, State.cells?, setReg, rowRegs, zeros]
    · simp [Op.instr, exec, State.next, State.cells?, setReg, rowRegs]
  -- count the 1s
  obtain ⟨s1, h1, hi1, hs1⟩ := count_spec (K := k) (c := a ++ b) k zeros s0 hi0 (by simp [zeros])
  -- the starts of the grids
  obtain ⟨s2, h2, hi2, hs2⟩ : ∃ u, Big (Stmt.block [.seq (.op (.copy 14 1)) (.op (.inc 14)),
      .op (.copy 12 14)]) s1 u ∧
      Is [input k a b] (.num 0) { zeros with k := k, sb := k + 1, rowa := k + 1 } u ∧
      u.steps = s1.steps + 3 := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ := hi1
    refine ⟨?t1, ?big1, ?_⟩
    case big1 => grid_big_auto
    constructor
    · constructor <;> simp_all [Op.instr, exec, State.next, State.cells?, setReg, zeros, input]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
  -- k · k, and the start of the second grid
  obtain ⟨s3, w3, h3, hi3, e1, e2, e3, e4, e5, e6, hs3⟩ :=
    square_spec k _ _ hi2 (by simp [zeros])
  simp only [zeros] at e1 e2 e3 e4 e5 e6
  -- the answer vector
  obtain ⟨s4, h4, hi4, hs4⟩ : ∃ u, Big (Stmt.block [.op (.mkvec 17 15), .op (.const 7 0)]) s3 u ∧
      Is [input k a b, pfx (product k a b) ((0 : Nat) * k)] (.vec 1) { w3 with i := 0 } u ∧
      u.steps = s3.steps + 2 + 2 * (k * k) := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ := hi3
    refine ⟨?t2, ?big2, ?_⟩
    case big2 => grid_big_auto
    constructor
    · constructor <;>
        simp_all [Op.instr, exec, State.next, State.cells?, setReg, pfx_zero, length_product]
    · simp_all [Op.instr, exec, State.next, State.cells?, setReg]
      omega
  -- the rows
  obtain ⟨s5, h5, hst5, hh5, hr5, hs5⟩ := rows_spec ha hb k { w3 with i := 0 } s4 hi4 (by simp [e1])
    (by simp [e1]) (by simp [e5]) (by simp [e6]) (by simp [e4])
  have hb' : Big reference.main (init k a b) (exec (Op.copy 0 17).instr s5) := by
    rw [reference_main]
    refine Big.seq (Big.block_append (l₁ := defs) h0 (Big.block_cons h1
      (Big.block_append (l₁ := [_, _]) h2 (Big.block_cons h3
        (Big.block_append (l₁ := [_, _]) h4 (Big.block_cons h5 (Big.skip _))))))) (Big.op _ _ ?_)
    simp [exec, State.next, hst5]
  obtain ⟨f, hf, hfs, hfr, hfh, -, -⟩ := Program.run hb' rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    have hc : (exec (Op.copy 0 17).instr s5).steps = s5.steps + 1 := by simp [exec, State.next]
    have := steps_poly k
    simp only [e1, Nat.zero_add] at hs3 hs5
    omega
  · simp [Correct, answerRow, hfr, hfh, exec, State.next, setReg, hr5, hh5]

end BetterBound.Problems.GridProduct
