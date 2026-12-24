import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Problems.SortBits.Task

/-!
# The reference program for `sort-bits`

Bubble sort of the bits, in place in the input vector. A pass goes along the
first `end` cells and, at each pair of neighbours that reads 1 then 0, swaps
them. So a pass carries the first 1 it meets to the last cell of the pass, or
changes nothing if it meets no 1. After each pass the end moves one place to the
left, and the program stops when the end reaches 0 or 1. It never stops early,
even when a pass swapped nothing: that improvement, and better ones, are left for
visitors. Its work grows with the square of the row's length.

The program answers with the input vector itself. This file uses only Lean's
core library.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `bits`, the input; 1 `end`, where the pass stops; 2
`pos` and 3 `next`, the two neighbours a pass looks at; 4 `a` and 5 `b`, the bits
read there; 6 `zero`; 7 `one`.
-/

namespace BetterBound.Problems.SortBits

open BetterBound BetterBound.Lang BetterBound.Scheme

set_option linter.unusedSimpArgs false

/-! ## General facts about lists of bits

These say nothing about the program, and other problems could use them. -/

theorem getElem?_mid (D L : List Bool) (c : Bool) : (D ++ c :: L)[D.length]? = some c := by
  simp [List.getElem?_append_right]

theorem getElem?_mid_succ (D L : List Bool) (c y : Bool) :
    (D ++ c :: y :: L)[D.length + 1]? = some y := by
  rw [List.getElem?_append_right (by omega)]
  simp

theorem set_mid (D L : List Bool) (c z : Bool) : (D ++ c :: L).set D.length z = D ++ z :: L := by
  simp [List.set_append_right]

theorem set_mid_succ (D L : List Bool) (c y z : Bool) :
    (D ++ c :: y :: L).set (D.length + 1) z = D ++ c :: z :: L := by
  rw [List.set_append_right _ _ (by omega)]
  simp

/-- A row of the form `0…01…1` that holds the same digits as `x` is `sorted x`. -/
theorem eq_sorted_of_perm {x : List Bool} {a m : Nat}
    (h : (List.replicate a false ++ List.replicate m true).Perm x) :
    List.replicate a false ++ List.replicate m true = sorted x := by
  have hf := h.count_eq false
  have ht := h.count_eq true
  simp [List.count_replicate] at hf ht
  simp [sorted, ← hf, ← ht]

theorem sq_succ (e : Nat) : (e + 1) * (e + 1) = e * e + 2 * e + 1 := by
  simp [Nat.add_mul, Nat.mul_add]; omega

/-! ## One pass, on lists

`carry c l` is what a pass does to `c :: l`: when the bit it carries is 1, it
moves the 1 one place on (swapping it with a 0, or with an equal 1); when it is
0, it leaves the 0 behind and carries the next bit. -/

/-- A pass over `c :: l`. -/
def carry : Bool → List Bool → List Bool
  | c, [] => [c]
  | true, y :: r => y :: carry true r
  | false, y :: r => false :: carry y r

theorem carry_perm : ∀ (c : Bool) (l : List Bool), (carry c l).Perm (c :: l)
  | _, [] => List.Perm.refl _
  | true, y :: r => ((carry_perm true r).cons y).trans (List.Perm.swap true y r)
  | false, y :: r => (carry_perm y r).cons false

/-- A pass that carries a 1 takes it to the end. -/
theorem carry_true : ∀ l : List Bool, carry true l = l ++ [true]
  | [] => rfl
  | y :: r => by rw [carry, carry_true r]; rfl

/-- A pass ends with the bit it carried last, and when that bit is 0, the pass
met no 1. -/
theorem carry_last : ∀ (c : Bool) (l : List Bool),
    ∃ P b, carry c l = P ++ [b] ∧ (b = false → true ∉ P)
  | c, [] => ⟨[], c, rfl, by simp⟩
  | true, l => ⟨l, true, carry_true l, by simp⟩
  | false, y :: r => by
    obtain ⟨P, b, h, hb⟩ := carry_last y r
    exact ⟨false :: P, b, by rw [carry, h]; rfl, by simpa using hb⟩

/-! ## The program -/

/-- The reference program: bubble sort of the bits, in place. -/
def reference : Scheme.Program := scheme! "
(define (sort-bits bits)
  (define end (vector-length bits))
  (define pos 0)
  (define next 0)
  (define a 0)
  (define b 0)
  (define zero 0)
  (define one 1)
  ; one pass: look at the neighbours pos and next, from 0 and 1 up to the end;
  ; where a 1 comes first, put the second bit first and the 1 second, which
  ; swaps a 1 followed by a 0
  (define (pass)
    (if (not (= next end))
        (begin
          (set! a (vector-ref bits pos))
          (set! b (vector-ref bits next))
          (if (= a one)
              (begin
                (vector-set! bits pos b)
                (vector-set! bits next a)))
          (set! pos next)
          (set! next (+ next 1))
          (pass))))
  ; a pass, then the end one place to the left, until the end is 0 or 1
  (define (passes)
    (if (not (= end zero))
        (if (not (= end one))
            (begin
              (set! pos 0)
              (set! next 1)
              (pass)
              (set! end (- end 1))
              (passes)))))
  (passes)
  bits)"

/-! ## What it translates to -/

/-- One round of `pass`, before it calls itself. -/
def passStep : List Stmt := [.op (.read 4 0 2), .op (.read 5 0 3),
  .ite (.eq 4 7) (Stmt.block [.op (.write 0 2 5), .op (.write 0 3 4)]) .skip,
  .op (.copy 2 3), .op (.inc 3)]

/-- The body of `pass`. -/
def passBody : Stmt := .ite (.ne 3 1) (Stmt.block (passStep ++ [.again])) .skip

/-- The start of a pass. -/
def passStart : List Stmt := [.op (.const 2 0), .op (.const 3 1), .fix passBody, .op (.dec 1)]

/-- The body of `passes`. -/
def passesBody : Stmt :=
  .ite (.ne 1 6) (.ite (.ne 1 7) (Stmt.block (passStart ++ [.again])) .skip) .skip

/-- The program's seven definitions. -/
def defs : List Stmt := [.op (.len 1 0), .op (.const 2 0), .op (.const 3 0), .op (.const 4 0),
  .op (.const 5 0), .op (.const 6 0), .op (.const 7 1)]

theorem reference_main : reference.main = Stmt.block (defs ++ [.fix passesBody]) := by
  decide +kernel

/-! ## One pass, on the machine

Every number in this program is the cast of a natural number. These rules keep
casts outside, as `↑(a + 1)`, the way `SortBytes/Swaps.lean` explains. -/

theorem pull_add_one (a : Nat) : (a : Int) + 1 = ((a + 1 : Nat) : Int) := by omega
theorem pull_sub_one (a : Nat) : ((a + 1 : Nat) : Int) - 1 = (a : Int) := by omega

attribute [-simp] Int.natCast_add
attribute [local simp] Int.natCast_nonneg pull_add_one pull_sub_one

/-- What the program keeps in its registers: the end `E`, the positions `P` and
`N`, and the cells of the input vector. -/
structure Is (E P N : Nat) (cells : List Bool) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = [cells]
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num E
  r2 : s.regs 2 = .num P
  r3 : s.regs 3 = .num N
  r4 : ∃ v, s.regs 4 = .num v
  r5 : ∃ v, s.regs 5 = .num v
  r6 : s.regs 6 = .num 0
  r7 : s.regs 7 = .num 1

theorem Is.tick {E P N : Nat} {cells : List Bool} {s : State}
    (h : Is E P N cells s) (k : Nat) : Is E P N cells (Lang.tick s k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- A round of `pass` at a 1: the second bit moves to the first place and the 1
to the second. -/
theorem round_one {E : Nat} {D L : List Bool} {y : Bool} {s : State}
    (hs : Is E D.length (D.length + 1) (D ++ true :: y :: L) s) (hE : D.length + 1 ≠ E) :
    ∃ u, BigK passBody s u true ∧
      Is E (D ++ [y]).length ((D ++ [y]).length + 1) ((D ++ [y]) ++ true :: L) u ∧
      u.steps = s.steps + 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨v4, h7⟩, ⟨v5, h8⟩, h9, h10⟩ := hs
  have hne : ((D.length + 1 : Nat) : Int) ≠ (E : Int) := by omega
  have g1 := getElem?_mid D (y :: L) true
  have g2 := getElem?_mid_succ D L true y
  have w1 := set_mid D (y :: L) true y
  have w2 := set_mid_succ D L y y true
  cases y <;>
  refine ⟨_, BigK.ite_ne_true h6 h4 hne (BigK.block_snoc
    (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_)
      (Big.block_cons (Big.ite_eq_true (m := 1) (n := 1) ?_ ?_ rfl
        (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_) (Big.skip _))))
      (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_) (Big.skip _))))))
    (BigK.again _ ?_)), ?_, ?_⟩ <;>
  (try constructor) <;>
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, g1, g2, w1, w2, exec, State.next, State.cells?, setReg, Op.instr]

/-- A round of `pass` at a 0: nothing changes, and the pass carries the next bit. -/
theorem round_zero {E : Nat} {D L : List Bool} {y : Bool} {s : State}
    (hs : Is E D.length (D.length + 1) (D ++ false :: y :: L) s) (hE : D.length + 1 ≠ E) :
    ∃ u, BigK passBody s u true ∧
      Is E (D ++ [false]).length ((D ++ [false]).length + 1) ((D ++ [false]) ++ y :: L) u ∧
      u.steps = s.steps + 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨v4, h7⟩, ⟨v5, h8⟩, h9, h10⟩ := hs
  have hne : ((D.length + 1 : Nat) : Int) ≠ (E : Int) := by omega
  have g1 := getElem?_mid D (y :: L) false
  have g2 := getElem?_mid_succ D L false y
  have hc : D ++ false :: y :: L = (D ++ [false]) ++ y :: L := by simp
  cases y <;>
  refine ⟨_, BigK.ite_ne_true h6 h4 hne (BigK.block_snoc
    (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_)
      (Big.block_cons (Big.ite_eq_false (m := 0) (n := 1) ?_ ?_ (by decide) (Big.skip _))
      (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_) (Big.skip _))))))
    (BigK.again _ ?_)), ?_, ?_⟩ <;>
  (try constructor) <;>
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, g1, g2, exec, State.next, State.cells?, setReg, Op.instr]

/-- A whole pass over the cells `D ++ c :: R` before `S`, from position `D.length`:
it leaves `D ++ carry c R` there. -/
theorem pass_loop {E : Nat} {S : List Bool} : ∀ (R D : List Bool) (c : Bool) (s : State),
    E = D.length + 1 + R.length → Is E D.length (D.length + 1) (D ++ c :: R ++ S) s →
    ∃ t, Big (.fix passBody) s t ∧
      Is E (D.length + R.length) (D.length + R.length + 1) (D ++ carry c R ++ S) t ∧
      t.steps ≤ s.steps + 9 * R.length + 1 := by
  intro R
  induction R with
  | nil =>
    intro D c s hE hs
    refine ⟨Lang.tick s 1, Big.fix_done (Big.ite_ne_false hs.r3 hs.r1 (by simp at hE; omega)
      (Big.skip _)), ?_, by simp⟩
    simpa [carry] using hs.tick 1
  | cons y R ih =>
    intro D c s hE hs
    have hE' : D.length + 1 ≠ E := by simp at hE; omega
    cases c with
    | true =>
      obtain ⟨u, hu, hu1, hus⟩ := round_one (L := R ++ S) (by simpa using hs) hE'
      obtain ⟨t, ht, ht1, hts⟩ := ih (D ++ [y]) true u (by simp at hE ⊢; omega)
        (by simpa using hu1)
      refine ⟨t, Big.fix_again hu ht, ?_, ?_⟩
      · simpa [carry, Nat.add_assoc, Nat.add_comm 1] using ht1
      · simp only [List.length_cons]; omega
    | false =>
      obtain ⟨u, hu, hu1, hus⟩ := round_zero (L := R ++ S) (by simpa using hs) hE'
      obtain ⟨t, ht, ht1, hts⟩ := ih (D ++ [false]) y u (by simp at hE ⊢; omega)
        (by simpa using hu1)
      refine ⟨t, Big.fix_again hu ht, ?_, ?_⟩
      · simpa [carry, Nat.add_assoc, Nat.add_comm 1] using ht1
      · simp only [List.length_cons]; omega

/-! ## All the passes -/

/-- The start of a pass: `pos` and `next` at the first two cells. -/
theorem start_spec {E P N : Nat} {cells : List Bool} {s : State} (hs : Is E P N cells s) :
    ∃ u, Big (.op (.const 2 0)) s (exec (Op.const 2 0).instr s) ∧
      Big (.op (.const 3 1)) (exec (Op.const 2 0).instr s) u ∧ Is E 0 1 cells u ∧
      u.steps = s.steps + 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨v4, h7⟩, ⟨v5, h8⟩, h9, h10⟩ := hs
  refine ⟨_, Big.op _ _ ?_, Big.op _ _ ?_, ?_, ?_⟩ <;> (try constructor) <;>
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, exec, State.next, setReg, Op.instr]

/-- The end of a pass: the end one place to the left. -/
theorem dec_spec {E P N : Nat} {cells : List Bool} {s : State} (hs : Is (E + 1) P N cells s) :
    Big (.op (.dec 1)) s (exec (Op.dec 1).instr s) ∧ Is E P N cells (exec (Op.dec 1).instr s) ∧
      (exec (Op.dec 1).instr s).steps = s.steps + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨v4, h7⟩, ⟨v5, h8⟩, h9, h10⟩ := hs
  refine ⟨Big.op _ _ ?_, ?_, ?_⟩ <;> (try constructor) <;>
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, exec, State.next, setReg, Op.instr]

/-- The digits after the end, once one more pass has put the bit `b` in front
of them: still 0s then 1s, and still no 0 after the end if a 1 is left before it. -/
theorem next_tail {P : List Bool} {b : Bool} {a m : Nat} (hb : b = false → true ∉ P)
    (ha : b = true → a = 0) : ∃ a' m', b :: (List.replicate a false ++ List.replicate m true) =
      List.replicate a' false ++ List.replicate m' true ∧ (true ∈ P → a' = 0) := by
  cases b with
  | true => exact ⟨0, m + 1, by simp [ha rfl, List.replicate_succ], fun _ => rfl⟩
  | false => exact ⟨a + 1, m, by simp [List.replicate_succ], fun h => absurd h (hb rfl)⟩

/-- The passes, from an end `e`: before the end lie the cells `P`, and after it
some 0s then some 1s, with no 0 there if a 1 is left in `P`. The passes leave
the row sorted, in at most `5 e² + e + 1` steps. -/
theorem passes_loop (x : List Bool) : ∀ (e : Nat) (P : List Bool) (a m I J : Nat) (s : State),
    P.length = e → Is e I J (P ++ (List.replicate a false ++ List.replicate m true)) s →
    (true ∈ P → a = 0) → (P ++ (List.replicate a false ++ List.replicate m true)).Perm x →
    ∃ t a' m', Big (.fix passesBody) s t ∧ t.status = .running ∧ t.regs 0 = .vec 0 ∧
      t.heap = [List.replicate a' false ++ List.replicate m' true] ∧
      (List.replicate a' false ++ List.replicate m' true).Perm x ∧
      t.steps ≤ s.steps + (5 * e * e + e + 1) := by
  intro e
  induction e with
  | zero =>
    intro P a m I J s hP hs _ hx
    have hP0 : P = [] := List.eq_nil_of_length_eq_zero hP
    subst hP0
    refine ⟨Lang.tick s 1, a, m, Big.fix_done (Big.ite_ne_false hs.r1 hs.r6 rfl (Big.skip _)),
      by simp [hs.status], by simp [hs.r0], by simpa using hs.heap, by simpa using hx, by simp⟩
  | succ e ih =>
    intro P a m I J s hP hs ha hx
    obtain ⟨c, R, rfl⟩ : ∃ c R, P = c :: R := by
      cases P with
      | nil => simp at hP
      | cons c R => exact ⟨c, R, rfl⟩
    have hR : R.length = e := by simpa using hP
    have hne0 : ((e + 1 : Nat) : Int) ≠ 0 := by omega
    cases R with
    | nil =>
      -- one cell left before the end: stop
      have he : e = 0 := by simpa using hR.symm
      subst he
      obtain ⟨a', m', hS, -⟩ := next_tail (P := []) (b := c) (a := a) (m := m) (by simp)
        (fun h => ha (by simp [h]))
      refine ⟨Lang.tick (Lang.tick (Lang.tick s 1) 1) 1, a', m',
        Big.fix_done (Big.ite_ne_true hs.r1 hs.r6 hne0
          (Big.ite_ne_false (by simpa using hs.r1) (by simpa using hs.r7) rfl (Big.skip _))),
        by simp [hs.status], by simp [hs.r0], ?_, ?_, by simp⟩
      · rw [← hS]; simpa using hs.heap
      · rw [← hS]; simpa using hx
    | cons y R' =>
      -- a pass, then the end one place to the left
      have hne1 : ((e + 1 : Nat) : Int) ≠ 1 := by simp at hR; omega
      have hs1 := (hs.tick 1).tick 1
      obtain ⟨u, hu1, hu2, hu, hus⟩ := start_spec hs1
      obtain ⟨v, hv, hv1, hvs⟩ := pass_loop (E := e + 1) (S := List.replicate a false ++ List.replicate m true)
        (y :: R') [] c u (by simp at hR ⊢; omega) (by simpa using hu)
      obtain ⟨Q, b, hQ, hb⟩ := carry_last c (y :: R')
      have hperm : (Q ++ b :: (List.replicate a false ++ List.replicate m true)).Perm x := by
        have h1 := (carry_perm c (y :: R')).append_right
          (List.replicate a false ++ List.replicate m true)
        rw [hQ] at h1
        exact (by simpa using h1 : (Q ++ b :: (List.replicate a false ++
          List.replicate m true)).Perm _).trans hx
      have hQl : Q.length = e := by
        have := (carry_perm c (y :: R')).length_eq
        rw [hQ] at this; simp at this hR; omega
      have hbm : b = true → a = 0 := by
        intro hbt
        apply ha
        have : b ∈ carry c (y :: R') := by rw [hQ]; simp
        rw [hbt] at this
        exact (carry_perm c (y :: R')).subset this
      obtain ⟨a', m', hS, ha'⟩ := next_tail (a := a) (m := m) hb hbm
      obtain ⟨hd, hd1, hds⟩ := dec_spec (E := e) (by simpa using hv1)
      rw [hQ, List.append_assoc, List.singleton_append, hS] at hd1
      obtain ⟨t, a'', m'', ht, ht1, ht2, ht3, ht4, hts⟩ :=
        ih Q a' m' _ _ (Lang.tick (exec (Op.dec 1).instr v) 1) hQl (hd1.tick 1) ha'
        (by rw [← hS]; exact hperm)
      have hbody : BigK passesBody s (Lang.tick (exec (Op.dec 1).instr v) 1) true :=
        BigK.ite_ne_true (k := true) hs.r1 hs.r6 hne0 (BigK.ite_ne_true (k := true)
          (by simpa using hs.r1) (by simpa using hs.r7) hne1
          (BigK.block_snoc (l := passStart)
            (Big.block_cons hu1 (Big.block_cons hu2 (Big.block_cons hv
              (Big.block_cons hd (Big.skip _)))))
            (BigK.again _ hd1.status)))
      refine ⟨t, a'', m'', Big.fix_again hbody ht, ht1, ht2, ht3, ht4, ?_⟩
      have hsq := sq_succ e
      simp only [List.length_cons, Lang.tick_steps] at hts hvs hus hR
      rw [Nat.mul_assoc] at hts
      rw [Nat.mul_assoc, hsq]
      generalize e * e = q at hts ⊢
      omega

/-! ## The whole program -/

/-- The state after the program's seven definitions. -/
theorem defs_spec (x : List Bool) :
    ∃ u, Big (Stmt.block defs) (init x) u ∧
      Is x.length 0 0 (x ++ (List.replicate 0 false ++ List.replicate 0 true)) u ∧
      u.steps = 7 := by
  simp only [defs]
  refine ⟨?t, ?big, ?is, ?st⟩
  case big =>
    repeat' first
      | exact Big.skip _
      | (apply Big.op
         simp [Op.instr, init, rowInit, State.init, rowRegs, exec, State.next, State.cells?,
           setReg])
      | apply Big.block_cons
  case is =>
    constructor <;> simp [init, rowInit, State.init, rowRegs, exec, State.next, State.cells?,
      setReg, Op.instr]
  case st => simp [init, rowInit, State.init, rowRegs, exec, State.next, State.cells?, Op.instr]

/-- The reference program sorts every row of n bits in at most `5 n² + n + 9`
steps. -/
theorem reference_spec (x : List Bool) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 5 * x.length * x.length + 1 * x.length + 9 ∧
      Correct x (run reference.code f (init x)) := by
  obtain ⟨u, hu, hu1, hus⟩ := defs_spec x
  obtain ⟨t, a, m, ht, ht1, ht2, ht3, ht4, hts⟩ :=
    passes_loop x x.length x 0 0 0 0 u rfl hu1 (fun _ => rfl) (by simp)
  have hb : Big reference.main (init x) t := by
    rw [reference_main]
    exact Big.block_append hu (Big.block_cons ht (Big.skip _))
  obtain ⟨f, hf, hfs, hfr, hfh, -, -⟩ := Program.run hb rfl rfl
  refine ⟨f, hf, by omega, ?_⟩
  simp [Correct, answerRow, hfr, hfh, ht2, ht3, eq_sorted_of_perm ht4]

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

end BetterBound.Problems.SortBits
