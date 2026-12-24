import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Problems.Multiply.Task

set_option linter.unusedSimpArgs false

/-!
# The reference program for `multiply`

School multiplication in binary. The program first finds `w`, the number of
digits of each number, by counting up to the row's length two at a time. It
makes a result row of `2w` cells, all 0. Then, for each digit `i` of `a` that is
1, it adds `b`, shifted up by `i` places, into the result: digit by digit with a
carry, as on paper, and the last carry goes into the cell just above. At the
end it turns the result row into a number. Its work grows with `w` squared.
This file uses only Lean's core library.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `row`, the input; 1 `n`, its length; 2 `w`; 3 `twice`;
4 `result`, the result row; 5 `i`, the digit of `a`; 6 `j`, the digit of `b`;
7 `pos`, the result's cell, `i + j`; 8 `bj`, where digit `j` of `b` is in the
row, `w + j`; 9 `carry`; 10 `bit`, a digit read; 11 `sum`; 12 `zero`; 13 `one`;
14 `answer`.

The input row is never changed: the result is a second vector, vector 1.
-/

namespace BetterBound.Problems.Multiply

open BetterBound BetterBound.Lang BetterBound.Scheme

/-! ## General facts

Facts about the numbers that lists of bits spell, and a way to run straight-line
code as a function. Nothing here is about this program. -/

/-- `l` with a bit `v` at position `p`: its value changes by the old bit's and
the new bit's place values. -/
theorem ofBits_set : ∀ (l : List Bool) (p : Nat) (v : Bool), p < l.length →
    ofBits (l.set p v) + 2 ^ p * (if l[p]?.getD false then 1 else 0) =
      ofBits l + 2 ^ p * (if v then 1 else 0)
  | [], _, _, h => by simp at h
  | b :: bs, 0, v, _ => by simp [ofBits]; cases b <;> cases v <;> simp <;> omega
  | b :: bs, p + 1, v, h => by
    have ih := ofBits_set bs p v (by simp at h; omega)
    simp only [List.set_cons_succ, ofBits, List.getElem?_cons_succ, Nat.pow_succ] at ih ⊢
    rw [Nat.mul_comm (2 ^ p) 2, Nat.mul_assoc, Nat.mul_assoc]
    omega

theorem ofBits_lt : ∀ l : List Bool, ofBits l < 2 ^ l.length
  | [] => by simp [ofBits]
  | b :: bs => by
    have := ofBits_lt bs
    simp only [ofBits, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- A 1 at position `q` is worth `2 ^ q`. -/
theorem le_ofBits_of_true : ∀ (l : List Bool) (q : Nat), l[q]? = some true → 2 ^ q ≤ ofBits l
  | [], _, h => by simp at h
  | b :: bs, 0, h => by simp at h; subst h; simp [ofBits]
  | b :: bs, q + 1, h => by
    have := le_ofBits_of_true bs q (by simpa using h)
    simp only [ofBits, Nat.pow_succ]; omega

theorem ofBits_take_succ : ∀ (l : List Bool) (i : Nat), i < l.length →
    ofBits (l.take (i + 1)) = ofBits (l.take i) + 2 ^ i * (if l[i]?.getD false then 1 else 0)
  | [], _, h => by simp at h
  | b :: bs, 0, _ => by simp [ofBits]
  | b :: bs, i + 1, h => by
    have ih := ofBits_take_succ bs i (by simp at h; omega)
    simp only [List.take_succ_cons, ofBits, List.getElem?_cons_succ, Nat.pow_succ] at ih ⊢
    rw [ih, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc]
    omega

theorem ofBits_take_lt (l : List Bool) (i : Nat) : ofBits (l.take i) < 2 ^ i :=
  Nat.lt_of_lt_of_le (ofBits_lt _) (Nat.pow_le_pow_right (by omega) (by simp [Nat.min_le_left]))

theorem ofBits_replicate_false : ∀ n, ofBits (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, ofBits, ofBits_replicate_false n]

/-! ### Adding a row of digits into another -/

/-- The sum bit of three bits. -/
def xor3 (a b c : Bool) : Bool := a != (b != c)
/-- The carry of three bits: whether at least two are 1. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Add the digits `D` into `R` from position `p` on, with carry `c` coming in. -/
def addAt : List Bool → List Bool → Nat → Bool → List Bool × Bool
  | R, [], _, c => (R, c)
  | R, d :: ds, p, c =>
    addAt (R.set p (xor3 d (R[p]?.getD false) c)) ds (p + 1) (maj d (R[p]?.getD false) c)

/-- The key fact about adding: if `addAt R D p c` gives the row `R'` and the
carry `c'`, then `R'` and `c'` together are worth `R` plus `D` shifted up by `p`
places, plus the carry coming in; the cells from `p + D.length` on are as in
`R`. -/
theorem addAt_spec : ∀ (D R : List Bool) (p : Nat) (c : Bool), p + D.length ≤ R.length →
    (addAt R D p c).1.length = R.length ∧
    (∀ q, p + D.length ≤ q → (addAt R D p c).1[q]? = R[q]?) ∧
    ofBits (addAt R D p c).1 + 2 ^ (p + D.length) * (if (addAt R D p c).2 then 1 else 0) =
      ofBits R + 2 ^ p * ((if c then 1 else 0) + ofBits D)
  | [], R, p, c, _ => by cases c <;> simp [addAt, ofBits]
  | d :: ds, R, p, c, h => by
    simp only [List.length_cons] at h ⊢
    have hp : p < R.length := by omega
    have hs := ofBits_set R p (xor3 d (R[p]?.getD false) c) hp
    obtain ⟨h1, h2, h3⟩ := addAt_spec ds (R.set p (xor3 d (R[p]?.getD false) c)) (p + 1)
      (maj d (R[p]?.getD false) c) (by simp; omega)
    simp only [List.length_set] at h1
    refine ⟨h1, ?_, ?_⟩
    · intro q hq
      rw [addAt, h2 q (by omega), List.getElem?_set_ne (by omega)]
    · rw [addAt, show p + (ds.length + 1) = p + 1 + ds.length by omega, h3]
      generalize R[p]?.getD false = y at hs
      generalize ofBits (R.set p (xor3 d y c)) = S at hs
      simp only [ofBits, Nat.pow_succ]
      generalize 2 ^ p = P at hs ⊢
      generalize ofBits ds = E
      cases d <;> cases y <;> cases c <;> simp [xor3, maj] at hs ⊢ <;>
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm] <;> omega

/-- Running straight-line code (no `fix`, no `again`) as a function: `none` for
a fault or for code it does not run. `ev_sound` turns a run of it into a `Big`
derivation, so `simp` can work out what a stretch of code with `if`s does. -/
def ev : Stmt → State → Option State
  | .skip, s => some s
  | .op o, s => if (exec o.instr s).status = .running then some (exec o.instr s) else none
  | .seq a b, s => match ev a s with
    | some u => ev b u
    | none => none
  | .ite (.eq x y) t e, s =>
    match s.regs x, s.regs y with
    | .num m, .num n => if m = n then ev t (tick s 1) else (ev e (tick s 1)).map (tick · 1)
    | _, _ => none
  | .ite (.ne x y) t e, s =>
    match s.regs x, s.regs y with
    | .num m, .num n => if m = n then ev e (tick s 1) else (ev t (tick s 1)).map (tick · 1)
    | _, _ => none
  | _, _ => none

theorem ev_sound : ∀ (c : Stmt) (s t : State), ev c s = some t → Big c s t
  | .skip, s, t, h => by simp [ev] at h; subst h; exact Big.skip _
  | .op o, s, t, h => by
    simp only [ev] at h
    split at h
    · cases h; exact Big.op _ _ (by assumption)
    · cases h
  | .seq a b, s, t, h => by
    simp only [ev] at h
    split at h
    · exact Big.seq (ev_sound a s _ (by assumption)) (ev_sound b _ t h)
    · cases h
  | .ite (.eq x y) c e, s, t, h => by
    simp only [ev] at h
    split at h
    · rename_i m n hx hy
      split at h
      · exact Big.ite_eq_true hx hy (by assumption) (ev_sound c _ t h)
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Big.ite_eq_false hx hy (by assumption) (ev_sound e _ r hr)
    · cases h
  | .ite (.ne x y) c e, s, t, h => by
    simp only [ev] at h
    split at h
    · rename_i m n hx hy
      split at h
      · exact Big.ite_ne_false hx hy (by assumption) (ev_sound e _ t h)
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Big.ite_ne_true hx hy (by assumption) (ev_sound c _ r hr)
    · cases h
  | .fix _, _, _, h => by simp [ev] at h
  | .again, _, _, h => by simp [ev] at h

/-- Keep casts outside, as `SortBytes/Swaps.lean` explains. -/
theorem pull_add_one (a : Nat) : (a : Int) + 1 = ((a + 1 : Nat) : Int) := by omega

attribute [-simp] Int.natCast_add Int.natCast_mul
attribute [local simp] Int.natCast_nonneg pull_add_one

/-! ## The program -/

/-- The reference program: school multiplication in binary. -/
def reference : Scheme.Program := scheme! "
(define (multiply row)
  (define n (vector-length row))
  (define w 0)
  (define twice 0)
  (define result 0)
  (define i 0)
  (define j 0)
  (define pos 0)
  (define bj 0)
  (define carry 0)
  (define bit 0)
  (define sum 0)
  (define zero 0)
  (define one 1)
  (define answer 0)
  ; w := half the row's length, counting twice up by 2
  (define (halve)
    (if (not (= twice n))
        (begin
          (set! w (+ w 1))
          (set! twice (+ twice 2))
          (halve))))
  ; add the digits of b into result from cell pos on, with a carry:
  ; sum counts the 1s among the carry, b's digit and result's digit
  (define (add-loop)
    (if (not (= j w))
        (begin
          (set! sum carry)
          (set! bit (vector-ref row bj))
          (if (= bit one) (set! sum (+ sum 1)))
          (set! bit (vector-ref result pos))
          (if (= bit one) (set! sum (+ sum 1)))
          (set! carry 0)
          (if (not (= sum zero))
              (if (not (= sum one))
                  (begin
                    (set! carry 1)
                    (set! sum (- sum 2)))))
          (vector-set! result pos sum)
          (set! j (+ j 1))
          (set! bj (+ bj 1))
          (set! pos (+ pos 1))
          (add-loop))))
  ; add b, shifted up by i places, into result; the last carry goes on top
  (define (add-shifted)
    (set! j 0)
    (set! bj w)
    (set! pos i)
    (set! carry 0)
    (add-loop)
    (vector-set! result pos carry))
  ; for each digit of a that is 1, add a shifted copy of b
  (define (outer)
    (if (not (= i w))
        (begin
          (set! bit (vector-ref row i))
          (if (= bit one) (add-shifted))
          (set! i (+ i 1))
          (outer))))
  (halve)
  (set! result (make-vector n 0))
  (outer)
  (set! answer (vector->number result))
  answer)"

/-- The program's fourteen definitions. -/
def defs : List Stmt := [.op (.len 1 0), .op (.const 2 0), .op (.const 3 0), .op (.const 4 0),
  .op (.const 5 0), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 0), .op (.const 11 0), .op (.const 12 0), .op (.const 13 1), .op (.const 14 0)]

/-- `halve`. -/
def halve : Stmt :=
  .fix (.ite (.ne 3 1) (Stmt.block [.op (.inc 2), Stmt.rep 2 (.op (.inc 3)), .again]) .skip)

/-- One round of `add-loop`, without its call of itself. -/
def addRound : List Stmt := [.op (.copy 11 9), .op (.read 10 0 8),
  .ite (.eq 10 13) (.op (.inc 11)) .skip, .op (.read 10 4 7),
  .ite (.eq 10 13) (.op (.inc 11)) .skip, .op (.const 9 0),
  .ite (.ne 11 12) (.ite (.ne 11 13) (Stmt.block [.op (.const 9 1), Stmt.rep 2 (.op (.dec 11))])
    .skip) .skip,
  .op (.write 4 7 11), .op (.inc 6), .op (.inc 8), .op (.inc 7)]

/-- `add-loop`. -/
def addLoop : Stmt := .fix (.ite (.ne 6 2) (Stmt.block (addRound ++ [.again])) .skip)

/-- `add-shifted`. -/
def addShifted : Stmt := Stmt.block [.op (.const 6 0), .op (.copy 8 2), .op (.copy 7 5),
  .op (.const 9 0), addLoop, .op (.write 4 7 9)]

/-- `outer`. -/
def outer : Stmt := .fix (.ite (.ne 5 2)
  (Stmt.block [.op (.read 10 0 5), .ite (.eq 10 13) addShifted .skip, .op (.inc 5), .again]) .skip)

theorem reference_main : reference.main =
    .seq (Stmt.block (defs ++ [halve, .op (.mkvec 4 1), outer, .op (.toNum 14 4)]))
      (.op (.copy 0 14)) := by decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-! ## Its proof -/

/-- What holds in `outer`, at digit `i` of the first number, with the result
row `R`. -/
structure OuterInv (w i : Nat) (row R : List Bool) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = [row, R]
  r0 : s.regs 0 = .vec 0
  r2 : s.regs 2 = .num (w : Int)
  r4 : s.regs 4 = .vec 1
  r5 : s.regs 5 = .num (i : Int)
  r12 : s.regs 12 = .num 0
  r13 : s.regs 13 = .num 1

/-- What holds in `add-loop`, at digit `j` of the second number, with carry `c`. -/
structure AddInv (w i j : Nat) (c : Bool) (row R : List Bool) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = [row, R]
  r0 : s.regs 0 = .vec 0
  r2 : s.regs 2 = .num (w : Int)
  r4 : s.regs 4 = .vec 1
  r5 : s.regs 5 = .num (i : Int)
  r12 : s.regs 12 = .num 0
  r13 : s.regs 13 = .num 1
  r6 : s.regs 6 = .num (j : Int)
  r7 : s.regs 7 = .num ((i + j : Nat) : Int)
  r8 : s.regs 8 = .num ((w + j : Nat) : Int)
  r9 : s.regs 9 = .num (if c then 1 else 0)

/-- One round of `add-loop`: one digit of the sum, and the carry. -/
theorem add_round {w i j : Nat} {c bx by' : Bool} {row R : List Bool} {s : State}
    (h : AddInv w i j c row R s) (hx : row[w + j]? = some bx) (hy : R[i + j]? = some by')
    (hl : i + j < R.length) :
    ∃ u, Big (Stmt.block addRound) s u ∧
      AddInv w i (j + 1) (maj bx by' c) row (R.set (i + j) (xor3 bx by' c)) u ∧
      u.steps ≤ s.steps + 19 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hy2 : R[i + j] = by' := by rw [List.getElem?_eq_getElem hl] at hy; simpa using hy
  cases hu : ev (Stmt.block addRound) s with
  | none =>
    exfalso
    cases bx <;> cases by' <;> cases c <;>
      simp [ev, addRound, Stmt.block, Stmt.rep, exec, State.next, State.cells?, State.put, setReg, tick, *] at hu
  | some u =>
    refine ⟨u, ev_sound _ _ _ hu, ?_⟩
    cases bx <;> cases by' <;> cases c <;>
      simp [ev, addRound, Stmt.block, Stmt.rep, exec, State.next, State.cells?, State.put, setReg, tick, *] at hu <;>
      subst hu <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [setReg, *, xor3, maj] <;> omega

theorem AddInv.tick {w i j : Nat} {c : Bool} {row R : List Bool} {s : State}
    (h : AddInv w i j c row R s) (k : Nat) : AddInv w i j c row R (Lang.tick s k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- `add-loop` adds the digits of `B` from digit `j` on into `R` from position
`i + j` on, as `addAt` does. -/
theorem add_loop {w i : Nat} {A B : List Bool} (hA : A.length = w) (hB : B.length = w)
    (hi : i < w) :
    ∀ k j c R s, j + k = w → R.length = 2 * w → AddInv w i j c (A ++ B) R s →
      ∃ t, Big addLoop s t ∧
        AddInv w i w (addAt R (B.drop j) (i + j) c).2 (A ++ B) (addAt R (B.drop j) (i + j) c).1 t ∧
        t.steps ≤ s.steps + 21 * k + 1 := by
  intro k
  induction k with
  | zero =>
    intro j c R s hj _ hs
    have hj' : j = w := by omega
    subst hj'
    have hd : B.drop j = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    refine ⟨Lang.tick s 1, Big.fix_done (Big.ite_ne_false hs.r6 hs.r2 rfl (Big.skip _)), ?_,
      by simp⟩
    simpa [addAt] using hs.tick 1
  | succ k ih =>
    intro j c R s hj hR hs
    have hjB : j < B.length := by omega
    have hl : i + j < R.length := by omega
    have hx : (A ++ B)[w + j]? = some B[j] := by
      rw [List.getElem?_append_right (by omega), show w + j - A.length = j by omega,
        List.getElem?_eq_getElem hjB]
    have hy : R[i + j]? = some R[i + j] := List.getElem?_eq_getElem hl
    obtain ⟨u, hu, hu1, hus⟩ := add_round (hs.tick 1) hx hy hl
    have hbody : BigK (Stmt.ite (.ne 6 2) (Stmt.block (addRound ++ [.again])) .skip) s
        (Lang.tick u 1) true :=
      BigK.ite_ne_true hs.r6 hs.r2 (by omega) (BigK.block_snoc hu (BigK.again _ hu1.status))
    obtain ⟨t, ht, ht1, hts⟩ := ih (j + 1) _ _ _ (by omega) (by simp [hR]) (hu1.tick 1)
    refine ⟨t, Big.fix_again hbody ht, ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons hjB, addAt, hy]
      simpa [Nat.add_assoc] using ht1
    · simp at hts hus; omega

theorem OuterInv.tick {w i : Nat} {row R : List Bool} {s : State}
    (h : OuterInv w i row R s) (k : Nat) : OuterInv w i row R (Lang.tick s k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `add-shifted` adds `B`, shifted up by `i` places, into `R`. -/
theorem add_shifted {w i : Nat} {A B R : List Bool} {s : State} (hA : A.length = w)
    (hB : B.length = w) (hi : i < w) (hR : R.length = 2 * w) (hv : ofBits R < 2 ^ (i + w))
    (hs : OuterInv w i (A ++ B) R s) :
    ∃ t R', Big addShifted s t ∧ OuterInv w i (A ++ B) R' t ∧ R'.length = 2 * w ∧
      ofBits R' = ofBits R + 2 ^ i * ofBits B ∧ t.steps ≤ s.steps + 21 * w + 6 := by
  -- the four statements before `add-loop`
  obtain ⟨u, hu, hu1, hus⟩ : ∃ u, Big (Stmt.block [.op (.const 6 0), .op (.copy 8 2),
      .op (.copy 7 5), .op (.const 9 0)]) s u ∧ AddInv w i 0 false (A ++ B) R u ∧
      u.steps = s.steps + 4 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
    cases hu : ev (Stmt.block [.op (.const 6 0), .op (.copy 8 2), .op (.copy 7 5),
        .op (.const 9 0)]) s with
    | none => exfalso; simp [ev, Stmt.block, exec, State.next, State.put, setReg, *] at hu
    | some u =>
      refine ⟨u, ev_sound _ _ _ hu, ?_⟩
      simp [ev, Stmt.block, exec, State.next, State.put, setReg, *] at hu
      subst hu
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [setReg, *] <;> omega
  obtain ⟨v, hv1, hv2, hvs⟩ := add_loop hA hB hi w 0 false R u (by omega) hR hu1
  simp only [List.drop_zero, Nat.add_zero] at hv2
  obtain ⟨hl, hq, hval⟩ := addAt_spec B R i false (by omega)
  generalize addAt R B i false = r at hl hq hval hv2
  obtain ⟨R1, c⟩ := r
  simp only at hl hq hval hv2
  -- the cell at `i + w` was 0, and is still
  have hz : R1[i + w]? = some false := by
    rw [hq (i + w) (by omega)]
    cases h : R[i + w]? with
    | none => simp at h; omega
    | some b =>
      cases b
      · rfl
      · have := le_ofBits_of_true R (i + w) h; omega
  have hlt : i + w < R1.length := by omega
  have hset := ofBits_set R1 (i + w) c hlt
  rw [hz] at hset
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hv2
  have h2w : i + w < 2 * w := by omega
  refine ⟨exec (Op.write 4 7 9).instr v, R1.set (i + w) c, Big.block_append hu
    (Big.block_cons hv1 (Big.op _ _ ?_)), ?_, by simp [hl, hR], ?_, ?_⟩
  · cases c <;> simp [exec, State.next, State.cells?, h1, h2, h5, h10, h12, hl, hR, h2w]
  · cases c <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [exec, State.next, State.cells?, h1, h2, h3, h4, h5, h6, h7, h8, h10, h12, hl, hR,
        h2w]
  · rw [hB] at hval; simp at hset hval; omega
  · simp [exec, State.next, State.cells?, h1, h2, h5, h10, h12, hl, hR,
      h2w]; omega

/-- One round of `outer`: look at digit `i` of the first number, and add the
second number, shifted up by `i` places, if that digit is 1. -/
theorem outer_round {w i : Nat} {A B R : List Bool} {s : State} (hA : A.length = w)
    (hB : B.length = w) (hi : i < w) (hR : R.length = 2 * w)
    (hv : ofBits R = ofBits (A.take i) * ofBits B) (hs : OuterInv w i (A ++ B) R s) :
    ∃ t R', BigK (Stmt.ite (.ne 5 2) (Stmt.block ([.op (.read 10 0 5),
        .ite (.eq 10 13) addShifted .skip, .op (.inc 5)] ++ [.again])) .skip) s t true ∧
      OuterInv w (i + 1) (A ++ B) R' t ∧ R'.length = 2 * w ∧
      ofBits R' = ofBits (A.take (i + 1)) * ofBits B ∧ t.steps ≤ s.steps + (21 * w + 11) := by
  have hiA : i < A.length := by omega
  have hrow : (A ++ B)[i]? = some A[i] := by
    rw [List.getElem?_append_left hiA, List.getElem?_eq_getElem hiA]
  have htake := ofBits_take_succ A i hiA
  rw [List.getElem?_eq_getElem hiA] at htake
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
  -- reading the digit
  have hr : (exec (Op.read 10 0 5).instr (Lang.tick s 1)).status = .running := by
    simp [exec, State.next, State.cells?, h1, h2, h3, h6, hrow]
  have hu : OuterInv w i (A ++ B) R (exec (Op.read 10 0 5).instr (Lang.tick s 1)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [exec, State.next, State.cells?, State.put, setReg, h1, h2, h3, h4, h5, h6, h7, h8, hrow]
  have hu10 : (exec (Op.read 10 0 5).instr (Lang.tick s 1)).regs 10 =
      .num (if A[i] then 1 else 0) := by
    simp [exec, State.next, State.cells?, State.put, setReg, h1, h2, h3, h6, hrow]
  have hus : (exec (Op.read 10 0 5).instr (Lang.tick s 1)).steps = s.steps + 2 := by
    simp [exec, State.next, State.cells?, h1, h2, h3, h6, hrow]
  have hne : (i : Int) ≠ (w : Int) := by omega
  -- the last statement, `(set! i (+ i 1))`
  have hinc : ∀ t R', OuterInv w i (A ++ B) R' t →
      Big (.op (.inc 5)) t (exec (Op.inc 5).instr t) ∧
      OuterInv w (i + 1) (A ++ B) R' (exec (Op.inc 5).instr t) ∧
      (exec (Op.inc 5).instr t).steps = t.steps + 1 := by
    intro t R' ht
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := ht
    refine ⟨Big.op _ _ (by simp [exec, State.next, g1, g6]), ?_, by simp [exec, State.next, g6]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [exec, State.next, State.put, setReg, g1, g2, g3, g4, g5, g6, g7, g8]
  cases ha : A[i] with
  | true =>
    rw [ha] at hu10 htake
    have hlt : ofBits R < 2 ^ (i + w) := by
      rw [hv, Nat.pow_add, ← hB]
      exact Nat.mul_lt_mul'' (ofBits_take_lt A i) (ofBits_lt B)
    obtain ⟨t, R', ht, ht1, hl, hval, hts⟩ := add_shifted hA hB hi hR hlt (hu.tick 1)
    obtain ⟨hb, hi1, his⟩ := hinc t R' ht1
    refine ⟨Lang.tick (exec (Op.inc 5).instr t) 1, R', BigK.ite_ne_true h6 h4 hne
      (BigK.block_snoc (Big.block_cons (Big.op _ _ hr) (Big.block_cons
        (Big.ite_eq_true hu10 hu.r13 rfl ht) (Big.block_cons hb (Big.block_nil _))))
        (BigK.again _ hi1.status)), hi1.tick 1, hl, ?_, ?_⟩
    · rw [hval, hv, htake]; simp [Nat.add_mul]
    · rw [Lang.tick_steps, his]; simp only [Lang.tick_steps] at hts; omega
  | false =>
    rw [ha] at hu10 htake
    obtain ⟨hb, hi1, his⟩ := hinc _ R ((hu.tick 1).tick 1)
    refine ⟨Lang.tick (exec (Op.inc 5).instr (Lang.tick (Lang.tick
      (exec (Op.read 10 0 5).instr (Lang.tick s 1)) 1) 1)) 1, R,
      BigK.ite_ne_true h6 h4 hne
      (BigK.block_snoc (Big.block_cons (Big.op _ _ hr) (Big.block_cons
        (Big.ite_eq_false hu10 hu.r13 (by decide) (Big.skip _)) (Big.block_cons hb (Big.block_nil _))))
        (BigK.again _ hi1.status)), hi1.tick 1, hR, ?_, ?_⟩
    · rw [hv, htake]; simp
    · rw [Lang.tick_steps, his, Lang.tick_steps, Lang.tick_steps, hus]; omega

/-- `outer` adds up the shifted copies of `B`, one for each digit 1 of `A`. -/
theorem outer_loop {w : Nat} {A B : List Bool} (hA : A.length = w) (hB : B.length = w) :
    ∀ k i R s, i + k = w → R.length = 2 * w → ofBits R = ofBits (A.take i) * ofBits B →
      OuterInv w i (A ++ B) R s →
      ∃ t R', Big outer s t ∧ OuterInv w w (A ++ B) R' t ∧ R'.length = 2 * w ∧
        ofBits R' = ofBits A * ofBits B ∧ t.steps ≤ s.steps + (21 * w + 11) * k + 1 := by
  intro k
  induction k with
  | zero =>
    intro i R s hi hR hv hs
    have hi' : i = w := by omega
    subst hi'
    refine ⟨Lang.tick s 1, R, Big.fix_done (Big.ite_ne_false hs.r5 hs.r2 rfl (Big.skip _)),
      hs.tick 1, hR, ?_, by simp⟩
    rw [hv, List.take_of_length_le (by omega)]
  | succ k ih =>
    intro i R s hi hR hv hs
    obtain ⟨u, R1, hu, hu1, hl, hval, hus⟩ := outer_round hA hB (by omega) hR hv hs
    obtain ⟨t, R', ht, ht1, hl', hval', hts⟩ := ih (i + 1) R1 u (by omega) hl hval hu1
    refine ⟨t, R', Big.fix_again hu ht, ht1, hl', hval', ?_⟩
    rw [Nat.mul_succ]; omega

/-- What holds in `halve`, after `k` rounds. -/
structure HalveInv (w k : Nat) (row : List Bool) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = [row]
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num ((2 * w : Nat) : Int)
  r2 : s.regs 2 = .num (k : Int)
  r3 : s.regs 3 = .num ((2 * k : Nat) : Int)
  r5 : s.regs 5 = .num 0
  r12 : s.regs 12 = .num 0
  r13 : s.regs 13 = .num 1

/-- `halve` counts `w` and `twice` up until `twice` is the row's length. -/
theorem halve_loop {w : Nat} {row : List Bool} :
    ∀ d k s, k + d = w → HalveInv w k row s →
      ∃ t, Big halve s t ∧ HalveInv w w row t ∧ t.steps = s.steps + 5 * d + 1 := by
  intro d
  induction d with
  | zero =>
    intro k s hk hs
    have hk' : k = w := by omega
    subst hk'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
    exact ⟨Lang.tick s 1, Big.fix_done (Big.ite_ne_false h6 h4 rfl (Big.skip _)),
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, by simp⟩
  | succ d ih =>
    intro k s hk hs
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
    obtain ⟨u, hu, hu1, hus⟩ : ∃ u, Big (Stmt.block [.op (.inc 2), Stmt.rep 2 (.op (.inc 3))])
        (Lang.tick s 1) u ∧ HalveInv w (k + 1) row u ∧ u.steps = s.steps + 4 := by
      cases hu : ev (Stmt.block [.op (.inc 2), Stmt.rep 2 (.op (.inc 3))]) (Lang.tick s 1) with
      | none => exfalso; simp [ev, Stmt.block, Stmt.rep, exec, State.next, State.put, setReg, *] at hu
      | some u =>
        refine ⟨u, ev_sound _ _ _ hu, ?_⟩
        simp [ev, Stmt.block, Stmt.rep, exec, State.next, State.put, setReg, *] at hu
        subst hu
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [setReg, *] <;> omega
    have hne : ((2 * k : Nat) : Int) ≠ ((2 * w : Nat) : Int) := by omega
    have hbody : BigK (Stmt.ite (.ne 3 1)
        (Stmt.block ([.op (.inc 2), Stmt.rep 2 (.op (.inc 3))] ++ [.again])) .skip) s
        (Lang.tick u 1) true :=
      BigK.ite_ne_true h6 h4 hne (BigK.block_snoc hu (BigK.again _ hu1.status))
    obtain ⟨t, ht, ht1, hts⟩ := ih (k + 1) (Lang.tick u 1) (by omega)
      (by obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hu1
          exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩)
    refine ⟨t, Big.fix_again hbody ht, ht1, ?_⟩
    simp at hts; omega

/-! ## The whole program -/

/-- The whole program, on the row of `A`'s digits followed by `B`'s. -/
theorem main_spec {w : Nat} {A B : List Bool} (hA : A.length = w) (hB : B.length = w) :
    ∃ t, Big reference.main (rowInit (A ++ B)) t ∧
      t.regs 0 = .num ((ofBits A * ofBits B : Nat) : Int) ∧
      t.steps ≤ 21 * (w * w) + 24 * w + 19 := by
  -- the definitions
  obtain ⟨s0, hs0, hs01, hs0s⟩ : ∃ s0, Big (Stmt.block defs) (rowInit (A ++ B)) s0 ∧
      HalveInv w 0 (A ++ B) s0 ∧ s0.steps = 14 := by
    cases hu : ev (Stmt.block defs) (rowInit (A ++ B)) with
    | none =>
      exfalso
      simp [ev, defs, Stmt.block, exec, State.next, State.put, State.cells?, setReg, rowInit,
        State.init, rowRegs] at hu
    | some u =>
      refine ⟨u, ev_sound _ _ _ hu, ?_⟩
      simp [ev, defs, Stmt.block, exec, State.next, State.put, State.cells?, setReg, rowInit,
        State.init, rowRegs] at hu
      subst hu
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [setReg, rowRegs, hA, hB] <;> omega
  -- `halve`
  obtain ⟨t1, ht1, ht11, ht1s⟩ := halve_loop w 0 s0 (by omega) hs01
  -- `(set! result (make-vector n 0))`
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := ht11
  have hmk : (exec (Op.mkvec 4 1).instr t1).status = .running := by
    simp [exec, State.next, g1, g4]
  have hm1 : OuterInv w 0 (A ++ B) (List.replicate (2 * w) false) (exec (Op.mkvec 4 1).instr t1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [exec, State.next, State.put, setReg, g1, g2, g3, g4, g5, g6, g7, g8, g9]
  have hms : (exec (Op.mkvec 4 1).instr t1).steps = t1.steps + 1 + 2 * (2 * w) := by
    simp [exec, State.next, g4]; omega
  -- `outer`
  obtain ⟨t3, R, ht3, ht31, hl, hval, ht3s⟩ := outer_loop hA hB w 0 _ _ (by omega)
    (by simp) (by simp [ofBits_replicate_false, ofBits]) hm1
  -- `(set! answer (vector->number result))`, then the answer into register 0
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := ht31
  have hn : (exec (Op.toNum 14 4).instr t3).status = .running := by
    simp [exec, State.next, State.cells?, f1, f2, f5]
  have hn14 : (exec (Op.toNum 14 4).instr t3).regs 14 = .num ((ofBits A * ofBits B : Nat) : Int) := by
    simp [exec, State.next, State.cells?, State.put, setReg, f2, f5, hval]
  have hns : (exec (Op.toNum 14 4).instr t3).steps = t3.steps + 1 + 2 * (2 * w) := by
    simp [exec, State.next, State.cells?, f2, f5, hl]; omega
  refine ⟨exec (Op.copy 0 14).instr (exec (Op.toNum 14 4).instr t3), ?_, ?_, ?_⟩
  · rw [reference_main]
    exact Big.seq (Big.block_append hs0 (Big.block_cons ht1 (Big.block_cons (Big.op _ _ hmk)
      (Big.block_cons ht3 (Big.block_cons (Big.op _ _ hn) (Big.block_nil _))))))
      (Big.op _ _ (by simp [exec, State.next, State.cells?, f1, f2, f5]))
  · simp [exec, State.next, State.put, setReg, State.cells?, f2, f5, hval]
  · have e : (21 * w + 11) * w = 21 * (w * w) + 11 * w := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have : (exec (Op.copy 0 14).instr (exec (Op.toNum 14 4).instr t3)).steps =
        (exec (Op.toNum 14 4).instr t3).steps + 1 := by simp [exec, State.next]
    omega

/-- The reference program multiplies two numbers of `n` binary digits in at most
`21 n² + 24 n + 20` steps. -/
theorem reference_spec (x : List (Bool × Bool)) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 21 * x.length * x.length + 24 * x.length + 20 ∧
      Correct x (run reference.code f (init x)) := by
  obtain ⟨t, ht, ht0, hts⟩ := main_spec (A := x.map (·.1)) (B := x.map (·.2)) (w := x.length)
    (by simp) (by simp)
  obtain ⟨f, hf, hfs, hfr, -, -⟩ := Program.run ht rfl rfl
  have hi : init x = rowInit (x.map (·.1) ++ x.map (·.2)) := rfl
  rw [hi]
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs, Nat.mul_assoc]; omega
  · simp only [Correct, hfr, ht0, first, second]

end BetterBound.Problems.Multiply
