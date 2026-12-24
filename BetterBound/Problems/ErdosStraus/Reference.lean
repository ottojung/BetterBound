import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Space
import BetterBound.Problems.ErdosStraus.Search

set_option linter.unusedSimpArgs false

/-!
# The reference program for `erdos-straus`

A plain brute-force search, done with nothing but adding and taking away 1, and
then the answer row written out one digit at a time.

1. **The search** (`Search.lean`). For every a from n down to 1, and every b from
   2n² down to 1, the program works out `num = n·a·b` and `den = 4ab - na - nb`
   by counting, and tests by counting whether `den` is at least 1 and divides
   `num`. Each time a pair passes, it writes down a, b, `num` and `den` in `fa`,
   `fb`, `fnum` and `fden`. It always tries every pair, about `10 n⁷` steps.
   Why the bounds 1 ≤ a ≤ n and 1 ≤ b ≤ 2n² are enough is in `Bounds.lean`.
2. **No pair.** If `fa` is still 0, the answer is the empty row: 4/n is no sum
   of three such fractions.
3. **c.** Otherwise `c = fnum / fden` completes 4/n = 1/a + 1/b + 1/c. The
   program finds it by counting `fnum` down to 0, with a second counter that
   counts down from `fden`, starts again at `fden` whenever it reaches 0, and
   adds 1 to `c` each time it does.
4. **The row.** The width `w` is the number of binary digits of `fnum`, found
   with `number->vector` and `vector-length`; a, b and c are all at most `fnum`,
   so they fit. The program makes a row of `4w + 1` cells, all 0, writes `w`
   1s, skips the 0, and then, for a, b and c in turn, copies the digits that
   `number->vector` gives into their place, leaving the rest of the place 0.

The proved bound is `40 n⁷ + 64 n⁶ + 28 n⁵ + 128 n⁴ + 38 n³ + 5 n² + 10 n + 100`
steps. This file uses only Lean's core library.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `n`, the input; 1 `zero`; 2 `a`; 3 `b`; 4 `bmax`; 5 `i`,
6 `j` and 7 `k`, counters; 8 `num`; 9 `den`; 10 `left` and 11 `count`, the
counters of the divisibility test and of the division; 12 `fa`, 13 `fb`,
14 `fnum` and 15 `fden`, the good pair found; 16 `c`; 17 `w`, the width;
18 `size`, the row's length; 19 `pos`, a cell of the row; 20 `bits`, the digits
of one number; 21 `len`, how many there are; 22 `bit`, one digit; 23 `one`;
24 `answer`, the row; 25 `x`, the parameter of `put-field`.
-/

namespace BetterBound.Problems.ErdosStraus

open BetterBound BetterBound.Lang BetterBound.Scheme

/-! ## General facts

Nothing here is about this program: binary digits, lists of bits, and a rule
for loops that count a register up. -/

/-- Binary digits do not depend on the fuel, once there is enough. -/
theorem toBitsAux_fuel : ∀ (f g x : Nat), x ≤ f → x ≤ g → toBitsAux f x = toBitsAux g x
  | 0, g, x, hf, _ => by
    have : x = 0 := by omega
    subst this; cases g <;> simp [toBitsAux]
  | f + 1, 0, x, _, hg => by
    have : x = 0 := by omega
    subst this; simp [toBitsAux]
  | f + 1, g + 1, x, hf, hg => by
    by_cases h : x = 0
    · simp [toBitsAux, h]
    · simp only [toBitsAux, h, ite_false]
      rw [toBitsAux_fuel f g (x / 2) (by omega) (by omega)]

theorem toBits_zero : toBits 0 = [] := by simp [toBits, toBitsAux]

theorem toBits_pos {x : Nat} (h : 0 < x) : toBits x = decide (x % 2 = 1) :: toBits (x / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  simp only [toBits, toBitsAux, show m + 1 ≠ 0 by omega, ite_false]
  rw [toBitsAux_fuel m ((m + 1) / 2) ((m + 1) / 2) (by omega) (by omega)]

/-- A number below `2 ^ w` written with exactly `w` digits is its binary digits
followed by 0s. -/
theorem digits_eq : ∀ (w x : Nat), x < 2 ^ w →
    digits w x = toBits x ++ List.replicate (w - (toBits x).length) false
  | 0, x, h => by
    have : x = 0 := by simp at h; omega
    subst this; simp [digits, toBits_zero]
  | w + 1, x, h => by
    by_cases hx : x = 0
    · subst hx
      have ih := digits_eq w 0 (Nat.two_pow_pos w)
      simp only [toBits_zero, List.length_nil, Nat.sub_zero, List.nil_append] at ih
      simp [digits, ih, toBits_zero, List.replicate_succ]
    · have ih := digits_eq w (x / 2) (by rw [Nat.pow_succ] at h; omega)
      rw [toBits_pos (by omega)]
      simp only [digits, List.cons_append, List.length_cons, ih]
      rw [show w + 1 - ((toBits (x / 2)).length + 1) = w - (toBits (x / 2)).length by omega]

/-- Writing at the first 0 after `P`. -/
theorem set_after (P : List Bool) (r : Nat) (v : Bool) :
    (P ++ List.replicate (r + 1) false).set P.length v = P ++ v :: List.replicate r false := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.replicate_succ]
  rfl

/-- Skipping a 0 after `P`. -/
theorem skip_after (P : List Bool) (r : Nat) :
    P ++ List.replicate (r + 1) false = (P ++ [false]) ++ List.replicate r false := by
  simp [List.replicate_succ]

/-- A loop `(if (not (= k z)) (begin body ... (f)))` on a counter `k` that goes
up by one each round to the value `m` held in `z`, with an invariant `P i` at
`k = i`. If each round costs at most `c` steps besides the jump back to the top,
the loop costs at most `(m - i)(c + 1) + 1` from `k = i`. -/
theorem loopUp_spec {k z : Reg} {body : List Stmt} (P : Nat → State → Prop) (c m : Nat)
    (hP : ∀ i s, P i s →
      s.status = .running ∧ s.regs k = .num (i : Int) ∧ s.regs z = .num (m : Int))
    (htick : ∀ i s, P i s → P i (tick s 1))
    (hbody : ∀ i s, i < m → P i s →
      ∃ t, Big (Stmt.block body) (tick s 1) t ∧ P (i + 1) t ∧ t.steps ≤ s.steps + c) :
    ∀ d i s, i + d = m → P i s →
      ∃ t, Big (loop k z body) s t ∧ P m t ∧ t.steps ≤ s.steps + d * (c + 1) + 1 := by
  intro d
  induction d with
  | zero =>
    intro i s hi hs
    have him : i = m := by omega
    subst him
    obtain ⟨_, hk, hz⟩ := hP i s hs
    exact ⟨_, Big.fix_done (Big.ite_ne_false hk hz rfl (Big.skip _)), htick i s hs, by simp⟩
  | succ d ih =>
    intro i s hi hs
    obtain ⟨hrun, hk, hz⟩ := hP i s hs
    obtain ⟨t, ht, hPt, hts⟩ := hbody i s (by omega) hs
    have hrt := (hP (i + 1) t hPt).1
    have h1 : BigK (Stmt.block (body ++ [.again])) (tick s 1) (tick t 1) true :=
      BigK.block_snoc ht (BigK.again t hrt)
    have h2 := BigK.ite_ne_true (e := Stmt.skip) hk hz (by omega) h1
    simp only [past_true] at h2
    obtain ⟨u, hu, hPu, hus⟩ := ih (i + 1) (tick t 1) (by omega) (htick (i + 1) t hPt)
    refine ⟨u, Big.fix_again h2 hu, hPu, ?_⟩
    simp only [tick_steps] at hus
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ## Number facts -/

/-- `n·a·b = (4ab - na - nb) · c` with `4ab > na + nb` is a solution. -/
theorem splits_of_mul {n a b c : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hlt : n * a + n * b < 4 * a * b) (hc : n * a * b = (4 * a * b - (n * a + n * b)) * c) :
    Splits n a b c := by
  have hN : 0 < n * a * b := Nat.mul_pos (Nat.mul_pos hn ha) hb
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at hc; omega
    · exact h0
  refine ⟨ha, hb, hc0, (splits_eq_iff n a b c).2 ?_⟩
  have hsub : c * (4 * a * b) - c * (n * a + n * b) = n * a * b := by
    rw [← Nat.mul_sub, Nat.mul_comm, hc]
  have hle : c * (n * a + n * b) ≤ c * (4 * a * b) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- a and b are at most `n·a·b`. -/
theorem three_le {n a b : Nat} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ≤ n * a * b ∧ b ≤ n * a * b := by
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.le_refl a)) hb
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul hn ha) (Nat.le_refl b)
  simp only [Nat.one_mul, Nat.mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-! ## The program -/

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (erdos-straus n)
  (define zero 0)
  (define a n)
  (define b 0)
  (define bmax 0)
  (define i n)
  (define j 0)
  (define k 0)
  (define num 0)
  (define den 0)
  (define left 0)
  (define count 0)
  (define fa 0)
  (define fb 0)
  (define fnum 0)
  (define fden 0)
  (define c 0)
  (define w 0)
  (define size 0)
  (define pos 0)
  (define bits 0)
  (define len 0)
  (define bit 0)
  (define one 1)
  (define answer 0)
  ; bmax := bmax + 2 k
  (define (add-two)
    (if (not (= k zero))
        (begin
          (set! k (- k 1))
          (set! bmax (+ bmax 1))
          (set! bmax (+ bmax 1))
          (add-two))))
  ; bmax := 2 n i, here 2 n n
  (define (make-bmax)
    (if (not (= i zero))
        (begin
          (set! i (- i 1))
          (set! k n)
          (add-two)
          (make-bmax))))
  ; num := num + k
  (define (add-one)
    (if (not (= k zero))
        (begin
          (set! k (- k 1))
          (set! num (+ num 1))
          (add-one))))
  ; num := num + n j
  (define (add-n)
    (if (not (= j zero))
        (begin
          (set! j (- j 1))
          (set! k n)
          (add-one)
          (add-n))))
  ; num := num + n b i, here n b a
  (define (add-nb)
    (if (not (= i zero))
        (begin
          (set! i (- i 1))
          (set! j b)
          (add-n)
          (add-nb))))
  ; den := den - k
  (define (take-one)
    (if (not (= k zero))
        (begin
          (set! k (- k 1))
          (set! den (- den 1))
          (take-one))))
  ; den := den + 4 j
  (define (add-four)
    (if (not (= j zero))
        (begin
          (set! j (- j 1))
          (set! den (+ den 1))
          (set! den (+ den 1))
          (set! den (+ den 1))
          (set! den (+ den 1))
          (add-four))))
  ; den := den + (4 b - n) i, here (4 b - n) a
  (define (add-4b-n)
    (if (not (= i zero))
        (begin
          (set! i (- i 1))
          (set! j b)
          (add-four)
          (set! k n)
          (take-one)
          (add-4b-n))))
  ; den := den - n i, here - n b
  (define (take-n)
    (if (not (= i zero))
        (begin
          (set! i (- i 1))
          (set! k n)
          (take-one)
          (take-n))))
  ; count left down to 0, and count down from den alongside, starting again at
  ; den whenever it reaches 0: count is back at den exactly when den is at least
  ; 1 and divides left
  (define (count-down)
    (if (not (= left zero))
        (begin
          (set! left (- left 1))
          (set! count (- count 1))
          (if (= count zero)
              (set! count den))
          (count-down))))
  ; try every b from b down to 1, with this a, and write down each good pair
  (define (try-b)
    (if (not (= b zero))
        (begin
          (set! num 0)
          (set! i a)
          (add-nb)
          (set! den 0)
          (set! i a)
          (add-4b-n)
          (set! i b)
          (take-n)
          (set! left num)
          (set! count den)
          (count-down)
          (if (= count den)
              (begin
                (set! fa a)
                (set! fb b)
                (set! fnum num)
                (set! fden den)))
          (set! b (- b 1))
          (try-b))))
  ; try every a from a down to 1, and every b from 2 n n down to 1
  (define (try-a)
    (if (not (= a zero))
        (begin
          (set! b bmax)
          (try-b)
          (set! a (- a 1))
          (try-a))))
  ; c := how many times fden fits into left, counting left down to 0
  (define (divide)
    (if (not (= left zero))
        (begin
          (set! left (- left 1))
          (set! count (- count 1))
          (if (= count zero)
              (begin
                (set! count fden)
                (set! c (+ c 1))))
          (divide))))
  ; size := size + 4 k
  (define (add-four-k)
    (if (not (= k zero))
        (begin
          (set! k (- k 1))
          (set! size (+ size 1))
          (set! size (+ size 1))
          (set! size (+ size 1))
          (set! size (+ size 1))
          (add-four-k))))
  ; write 1s from pos up to w
  (define (ones)
    (if (not (= pos w))
        (begin
          (vector-set! answer pos one)
          (set! pos (+ pos 1))
          (ones))))
  ; copy the digits of bits from i on into the row from pos on
  (define (copy-bits)
    (if (not (= i len))
        (begin
          (set! bit (vector-ref bits i))
          (vector-set! answer pos bit)
          (set! pos (+ pos 1))
          (set! i (+ i 1))
          (copy-bits))))
  ; leave the rest of the place 0
  (define (pad)
    (if (not (= i w))
        (begin
          (set! pos (+ pos 1))
          (set! i (+ i 1))
          (pad))))
  ; write x with w digits, least significant first, from pos on
  (define (put-field x)
    (set! bits (number->vector x))
    (set! len (vector-length bits))
    (set! i 0)
    (copy-bits)
    (pad))
  (make-bmax)
  (try-a)
  (if (= fa zero)
      (set! answer (make-vector zero 0))
      (begin
        (set! left fnum)
        (set! count fden)
        (divide)
        (set! bits (number->vector fnum))
        (set! w (vector-length bits))
        (set! k w)
        (add-four-k)
        (set! size (+ size 1))
        (set! answer (make-vector size 0))
        (set! pos 0)
        (ones)
        (set! pos (+ pos 1))
        (put-field fa)
        (put-field fb)
        (put-field c)))
  answer)"

/-- `divide`. -/
def divide : Stmt := loop 10 1 [.op (.dec 10), .op (.dec 11),
  .ite (.eq 11 1) (Stmt.block [.op (.copy 11 15), .op (.inc 16)]) .skip]

/-- `add-four-k`: `size := size + 4 k`. -/
def addFourK : Stmt := loop 7 1 (.op (.dec 7) :: List.replicate 4 (.op (.inc 18)))

/-- `ones`. -/
def ones : Stmt := loop 19 17 [.op (.write 24 19 23), .op (.inc 19)]

/-- `copy-bits`. -/
def copyBits : Stmt :=
  loop 5 21 [.op (.read 22 20 5), .op (.write 24 19 22), .op (.inc 19), .op (.inc 5)]

/-- `pad`. -/
def pad : Stmt := loop 5 17 [.op (.inc 19), .op (.inc 5)]

/-- `(put-field src)`: store the argument in `x`, then the procedure's forms. -/
def putField (src : Reg) : Stmt := Stmt.block [.op (.copy 25 src),
  Stmt.block [.op (.toBits 20 25), .op (.len 21 20), .op (.const 5 0), copyBits, pad]]

/-- The forms that build the row. -/
def build : List Stmt :=
  [.op (.copy 10 14), .op (.copy 11 15), divide, .op (.toBits 20 14), .op (.len 17 20),
    .op (.copy 7 17), addFourK, .op (.inc 18), .op (.mkvec 24 18), .op (.const 19 0), ones,
    .op (.inc 19), putField 12, putField 13, putField 16]

/-- The last form of the body. -/
def final : Stmt := .ite (.eq 12 1) (.op (.mkvec 24 1)) (Stmt.block build)

/-- The program's twenty-four definitions. -/
def defs : List Stmt :=
  [.op (.const 1 0), .op (.copy 2 0), .op (.const 3 0), .op (.const 4 0), .op (.copy 5 0),
    .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0), .op (.const 10 0),
    .op (.const 11 0), .op (.const 12 0), .op (.const 13 0), .op (.const 14 0),
    .op (.const 15 0), .op (.const 16 0), .op (.const 17 0), .op (.const 18 0),
    .op (.const 19 0), .op (.const 20 0), .op (.const 21 0), .op (.const 22 0),
    .op (.const 23 1), .op (.const 24 0)]

theorem reference_main :
    reference.main = .seq (Stmt.block (defs ++ [makeB, tryA, final])) (.op (.copy 0 24)) := by
  decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-! ## c, and the row -/

/-- What holds while the row is built: register 24 refers to vector `R`, whose
cells are `P` followed by `r` 0s, and `pos` is just after `P`. -/
structure RowAt (w R : Nat) (P : List Bool) (r : Nat) (s : State) : Prop where
  status : s.status = .running
  r17 : s.regs 17 = .num (w : Int)
  r23 : s.regs 23 = .num 1
  r24 : s.regs 24 = .vec R
  lt : R < s.heap.length
  row : s.heap[R]? = some (P ++ List.replicate r false)
  r19 : s.regs 19 = .num (P.length : Int)

theorem RowAt.tick {w R r : Nat} {P : List Bool} {s : State} (h : RowAt w R P r s) (k : Nat) :
    RowAt w R P r (Lang.tick s k) :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩

/-- `(vector-set! answer pos b)` writes the bit `v` held in `b` into the first 0
after `P`. -/
theorem exec_write_row (u : State) (R r : Nat) (P : List Bool) (b : Reg) (v : Bool)
    (h24 : u.regs 24 = .vec R) (h6 : u.heap[R]? = some (P ++ List.replicate (r + 1) false))
    (h19 : u.regs 19 = .num (P.length : Int)) (hb : u.regs b = .num (if v then 1 else 0)) :
    exec (Op.write 24 19 b).instr u =
      { u.next 1 with heap := u.heap.set R (P ++ v :: List.replicate r false) } := by
  cases v <;> simp [Op.instr, exec, State.cells?, h24, h6, h19, hb, set_after, List.replicate_succ]

/-- `(vector-set! answer pos b)` then `(set! pos (+ pos 1))`, where `b` holds the
bit `v`. -/
theorem write_step {w R r : Nat} {P : List Bool} {u : State} (b : Reg) (v : Bool)
    (h : RowAt w R P (r + 1) u) (hb : u.regs b = .num (if v then 1 else 0)) :
    ∃ t, Big (Stmt.block [.op (.write 24 19 b), .op (.inc 19)]) u t ∧
      RowAt w R (P ++ [v]) r t ∧ (∀ r', r' ≠ 19 → t.regs r' = u.regs r') ∧
      (∀ j, j ≠ R → t.heap[j]? = u.heap[j]?) ∧ t.heap.length = u.heap.length ∧
      t.steps = u.steps + 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hw := exec_write_row u R r P b v h4 h6 h7 hb
  have hrow : (u.heap.set R (P ++ v :: List.replicate r false))[R]? =
      some ((P ++ [v]) ++ List.replicate r false) := by
    rw [List.getElem?_set_self (by simpa using h5)]; simp
  refine ⟨_, Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_) (Big.skip _)),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals simp only [hw]
  all_goals simp [Op.instr, exec, State.next, setReg, h1, h2, h3, h4, h7, hrow, List.length_set, h5]
  all_goals first
    | (intro j hj h; exact absurd h hj)
    | (intro j hj; rw [List.getElem?_set_ne (Ne.symm hj)])
    | omega

/-- `(set! pos (+ pos 1))` past a 0. -/
theorem skip_step {w R r : Nat} {P : List Bool} {u : State} (h : RowAt w R P (r + 1) u) :
    ∃ t, Big (.op (.inc 19)) u t ∧ RowAt w R (P ++ [false]) r t ∧
      (∀ r', r' ≠ 19 → t.regs r' = u.regs r') ∧ t.heap = u.heap ∧ t.steps = u.steps + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h6' : u.heap[R]? = some ((P ++ [false]) ++ List.replicate r false) := by
    rw [← skip_after]; exact h6
  refine ⟨_, Big.op _ _ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals simp [Op.instr, exec, State.next, setReg, h1, h2, h3, h4, h6', h7]
  all_goals first | exact h5 | (intro r' h h'; exact absurd h' h)

/-- `ones` writes `w` 1s. -/
theorem ones_spec {w R : Nat} {s : State} (h : RowAt w R [] (4 * w + 1) s) :
    ∃ t, Big ones s t ∧ RowAt w R (List.replicate w true) (3 * w + 1) t ∧
      (∀ r', r' ≠ 19 → t.regs r' = s.regs r') ∧ t.heap.length = s.heap.length ∧
      t.steps ≤ s.steps + w * (3 + 1) + 1 := by
  obtain ⟨t, ht, ⟨h1, -, h3, h4⟩, hts⟩ := loopUp_spec (k := 19) (z := 17)
    (body := [.op (.write 24 19 23), .op (.inc 19)])
    (fun i u => RowAt w R (List.replicate i true) (4 * w + 1 - i) u ∧ i ≤ w ∧
      (∀ r', r' ≠ 19 → u.regs r' = s.regs r') ∧ u.heap.length = s.heap.length) 3 w
    (fun i u h => ⟨h.1.status, by simpa using h.1.r19, h.1.r17⟩)
    (fun i u h => ⟨h.1.tick 1, h.2.1, h.2.2.1, h.2.2.2⟩)
    (by
      intro i u hi ⟨hu, hiw, hf, hl⟩
      have hu' : RowAt w R (List.replicate i true) ((4 * w - i) + 1) (tick u 1) := by
        have : 4 * w + 1 - i = (4 * w - i) + 1 := by omega
        rw [this] at hu; exact hu.tick 1
      obtain ⟨t, ht, h1, h2, -, h4, h5⟩ := write_step 23 true hu' (by simpa using hu.r23)
      refine ⟨t, ht, ⟨?_, by omega, ?_, ?_⟩, by simp at h5; omega⟩
      · rw [show 4 * w + 1 - (i + 1) = 4 * w - i by omega, List.replicate_succ']; exact h1
      · intro r' hr'; rw [h2 r' hr', tick_regs, hf r' hr']
      · rw [h4, tick_heap, hl])
    w 0 s (by omega) ⟨by simpa using h, by omega, fun _ _ => rfl, rfl⟩
  exact ⟨t, ht, by rw [show 3 * w + 1 = 4 * w + 1 - w by omega]; exact h1, h3, h4, hts⟩

/-- `(set! bit (vector-ref bits i))`. -/
theorem exec_read (u : State) (id i : Nat) (B : List Bool) (hi : i < B.length)
    (h20 : u.regs 20 = .vec id) (hB : u.heap[id]? = some B) (h5 : u.regs 5 = .num (i : Int)) :
    exec (Op.read 22 20 5).instr u = (u.next 1).put 22 (.num (if B[i] then 1 else 0)) := by
  simp [Op.instr, exec, State.cells?, h20, hB, h5, List.getElem?_eq_getElem hi]

/-- `copy-bits` copies the digits `B` of vector `id` into the row after `P`. -/
theorem copyBits_spec {w R r id : Nat} {P B : List Bool} {s : State} (hBr : B.length ≤ r)
    (h : RowAt w R P r s) (h20 : s.regs 20 = .vec id) (hB : s.heap[id]? = some B)
    (hid : id ≠ R) (h5 : s.regs 5 = .num 0) (h21 : s.regs 21 = .num (B.length : Int)) :
    ∃ t, Big copyBits s t ∧ RowAt w R (P ++ B) (r - B.length) t ∧
      t.regs 5 = .num (B.length : Int) ∧
      (∀ r', r' ≠ 19 → r' ≠ 22 → r' ≠ 5 → t.regs r' = s.regs r') ∧
      t.heap.length = s.heap.length ∧ t.steps ≤ s.steps + B.length * (5 + 1) + 1 := by
  obtain ⟨t, ht, ⟨h1, -, -, -, h5', -, h7, h8⟩, hts⟩ := loopUp_spec (k := 5) (z := 21)
    (body := [.op (.read 22 20 5), .op (.write 24 19 22), .op (.inc 19), .op (.inc 5)])
    (fun i u => RowAt w R (P ++ B.take i) (r - i) u ∧ i ≤ B.length ∧ u.regs 20 = .vec id ∧
      u.heap[id]? = some B ∧ u.regs 5 = .num (i : Int) ∧ u.regs 21 = .num (B.length : Int) ∧
      (∀ r', r' ≠ 19 → r' ≠ 22 → r' ≠ 5 → u.regs r' = s.regs r') ∧
      u.heap.length = s.heap.length) 5 B.length
    (fun i u h => ⟨h.1.status, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
    (fun i u h => ⟨h.1.tick 1, h.2⟩)
    (by
      intro i u hi ⟨hu, hiB, hu20, hub, hu5, hu21, hf, hl⟩
      -- read the digit
      have hrd := exec_read (tick u 1) id i B hi (by simpa using hu20) (by simpa using hub)
        (by simpa using hu5)
      have hu1 : RowAt w R (P ++ B.take i) ((r - i - 1) + 1)
          (exec (Op.read 22 20 5).instr (tick u 1)) := by
        rw [hrd, show r - i - 1 + 1 = r - i by omega]
        exact ⟨by simp [State.next, hu.status], by simp [State.next, setReg, hu.r17],
          by simp [State.next, setReg, hu.r23], by simp [State.next, setReg, hu.r24],
          by simpa [State.next] using hu.lt, by simpa [State.next] using hu.row,
          by simp [State.next, setReg, hu.r19]⟩
      have hb22 : (exec (Op.read 22 20 5).instr (tick u 1)).regs 22 =
          .num (if B[i] then 1 else 0) := by
        rw [hrd]; simp [State.next, setReg]
      obtain ⟨t2, ht2, h21', h22, h23, h24, h25⟩ := write_step 22 B[i] hu1 hb22
      -- `i := i + 1`
      have ht2r : t2.status = .running := h21'.status
      let t3 := exec (Op.inc 5).instr t2
      have h5' : t2.regs 5 = .num (i : Int) := by
        rw [h22 5 (by decide), hrd]; simp [State.next, setReg, hu5]
      refine ⟨t3, Big.block_cons (Big.op _ _ ?_) (Big.block_append ht2
          (Big.block_cons (Big.op _ _ ?_) (Big.skip _))),
        ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hrd]; simp [State.next, hu.status]
      · simp [t3, Op.instr, exec, State.next, h5', ht2r]
      · simp [t3, Op.instr, exec, State.next, h5', ht2r]
      · simp [t3, Op.instr, exec, State.next, setReg, h5', h21'.r17]
      · simp [t3, Op.instr, exec, State.next, setReg, h5', h21'.r23]
      · simp [t3, Op.instr, exec, State.next, setReg, h5', h21'.r24]
      · simpa [t3, Op.instr, exec, State.next, setReg, h5'] using h21'.lt
      · have := h21'.row
        rw [show P ++ List.take i B ++ [B[i]] = P ++ List.take (i + 1) B by
          rw [List.take_succ_eq_append_getElem hi, List.append_assoc],
          show r - i - 1 = r - (i + 1) by omega] at this
        simpa [t3, Op.instr, exec, State.next, setReg, h5'] using this
      · have := h21'.r19
        simp only [List.length_append, List.length_take, List.length_singleton] at this ⊢
        simp [t3, Op.instr, exec, State.next, setReg, h5', this]
        omega
      · rw [show t3.regs 20 = t2.regs 20 by simp [t3, Op.instr, exec, State.next, setReg, h5'],
          h22 20 (by decide), hrd]
        simp [State.next, setReg, hu20]
      · rw [show t3.heap = t2.heap by simp [t3, Op.instr, exec, State.next, setReg, h5'],
          h23 id hid, hrd]
        simpa [State.next] using hub
      · simp [t3, Op.instr, exec, State.next, setReg, h5']
      · rw [show t3.regs 21 = t2.regs 21 by simp [t3, Op.instr, exec, State.next, setReg, h5'],
          h22 21 (by decide), hrd]
        simp [State.next, setReg, hu21]
      · intro r' a1 a2 a3
        rw [show t3.regs r' = t2.regs r' by simp [t3, Op.instr, exec, State.next, setReg, h5', a3],
          h22 r' a1, hrd]
        simp [State.next, setReg, a2, hf r' a1 a2 a3]
      · rw [show t3.heap = t2.heap by simp [t3, Op.instr, exec, State.next, setReg, h5'], h24,
          hrd]
        simpa [State.next] using hl
      · have : t3.steps = t2.steps + 1 := by simp [t3, Op.instr, exec, State.next, h5']
        rw [this, h25, hrd]
        simp [State.next])
    B.length 0 s (by omega) ⟨by simpa using h, by omega, h20, hB, h5, h21, fun _ _ _ _ => rfl, rfl⟩
  refine ⟨t, ht, by simpa using h1, h5', h7, h8, hts⟩

/-- `pad` leaves `w - L` more cells 0, moving `pos` and `i` up to `w`. -/
theorem pad_spec {w R r L : Nat} {P : List Bool} {s : State} (hL : L ≤ w) (hr : w - L ≤ r)
    (h : RowAt w R P r s) (h5 : s.regs 5 = .num (L : Int)) :
    ∃ t, Big pad s t ∧ RowAt w R (P ++ List.replicate (w - L) false) (r - (w - L)) t ∧
      (∀ r', r' ≠ 19 → r' ≠ 5 → t.regs r' = s.regs r') ∧ t.heap = s.heap ∧
      t.steps ≤ s.steps + (w - L) * (3 + 1) + 1 := by
  obtain ⟨t, ht, ⟨g1, -, -, -, g5, g6⟩, hts⟩ := loopUp_spec (k := 5) (z := 17)
    (body := [.op (.inc 19), .op (.inc 5)])
    (fun i u => RowAt w R (P ++ List.replicate (i - L) false) (r - (i - L)) u ∧ L ≤ i ∧ i ≤ w ∧
      u.regs 5 = .num (i : Int) ∧ (∀ r', r' ≠ 19 → r' ≠ 5 → u.regs r' = s.regs r') ∧
      u.heap = s.heap) 3 w
    (fun i u h => ⟨h.1.status, h.2.2.2.1, h.1.r17⟩)
    (fun i u h => ⟨h.1.tick 1, h.2⟩)
    (by
      intro i u hi ⟨hu, hLi, hiw, hu5, hf, hh⟩
      have hu' : RowAt w R (P ++ List.replicate (i - L) false) ((r - (i - L) - 1) + 1)
          (tick u 1) := by
        rw [show r - (i - L) - 1 + 1 = r - (i - L) by omega]; exact hu.tick 1
      obtain ⟨t2, b2, h2, h3, h4, h5⟩ := skip_step hu'
      have h5' : t2.regs 5 = .num (i : Int) := by rw [h3 5 (by decide)]; simpa using hu5
      let t3 := exec (Op.inc 5).instr t2
      refine ⟨t3, Big.block_cons b2 (Big.block_cons (Big.op _ _ ?_) (Big.skip _)),
        ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, ?_, ?_, ?_⟩, ?_⟩
      · simp [t3, Op.instr, exec, State.next, h5', h2.status]
      · simp [t3, Op.instr, exec, State.next, h5', h2.status]
      · simp [t3, Op.instr, exec, State.next, setReg, h5', h2.r17]
      · simp [t3, Op.instr, exec, State.next, setReg, h5', h2.r23]
      · simp [t3, Op.instr, exec, State.next, setReg, h5', h2.r24]
      · simpa [t3, Op.instr, exec, State.next, setReg, h5'] using h2.lt
      · have := h2.row
        rw [show P ++ List.replicate (i - L) false ++ [false] =
            P ++ List.replicate (i + 1 - L) false by
          rw [show i + 1 - L = (i - L) + 1 by omega, List.replicate_succ', List.append_assoc],
          show r - (i - L) - 1 = r - (i + 1 - L) by omega] at this
        simpa [t3, Op.instr, exec, State.next, setReg, h5'] using this
      · have := h2.r19
        simp only [List.length_append, List.length_replicate, List.length_singleton] at this ⊢
        simp [t3, Op.instr, exec, State.next, setReg, h5', this]
        omega
      · simp [t3, Op.instr, exec, State.next, setReg, h5']
      · intro r' a1 a2
        rw [show t3.regs r' = t2.regs r' by simp [t3, Op.instr, exec, State.next, setReg, h5', a2],
          h3 r' a1, tick_regs, hf r' a1 a2]
      · rw [show t3.heap = t2.heap by simp [t3, Op.instr, exec, State.next, setReg, h5'], h4,
          tick_heap, hh]
      · have : t3.steps = t2.steps + 1 := by simp [t3, Op.instr, exec, State.next, h5']
        rw [this, h5]; simp)
    (w - L) L s (by omega) ⟨by simpa using h, Nat.le_refl _, hL, h5, fun _ _ _ => rfl, rfl⟩
  exact ⟨t, ht, g1, g5, g6, hts⟩

/-- `(put-field src)` writes the number `x < 2 ^ w` held in `src` with `w`
digits after `P`. -/
theorem putField_spec {w R r : Nat} {P : List Bool} {s : State} (src : Reg) (x : Nat)
    (hsrc : s.regs src = .num (x : Int)) (hx : x < 2 ^ w) (hr : w ≤ r) (h : RowAt w R P r s) :
    ∃ t, Big (putField src) s t ∧ RowAt w R (P ++ digits w x) (r - w) t ∧
      (∀ r', r' ≠ 19 → r' ≠ 20 → r' ≠ 21 → r' ≠ 22 → r' ≠ 5 → r' ≠ 25 →
        t.regs r' = s.regs r') ∧
      t.steps ≤ s.steps + 8 * w + 6 := by
  have hB : (toBits x).length ≤ w := toBits_length_le_iff.2 hx
  obtain ⟨b1, r1, k1, f1, s1⟩ := copy_run 25 src s h.status
  let u1 := exec (Op.copy 25 src).instr s
  have k1' : u1.regs 25 = .num (x : Int) := by rw [k1, hsrc]
  let u2 := exec (Op.toBits 20 25).instr u1
  have e2r : ∀ r', u2.regs r' = if r' = 20 then .vec u1.heap.length else u1.regs r' := by
    intro r'; simp [u2, Op.instr, exec, State.next, setReg, k1']
  have e2h : u2.heap = u1.heap ++ [toBits x] := by simp [u2, Op.instr, exec, State.next, k1']
  have e2s : u2.steps = u1.steps + (1 + 2 * (toBits x).length) := by
    simp [u2, Op.instr, exec, State.next, k1']
  have e2st : u2.status = .running := by
    simp [u2, Op.instr, exec, State.next, k1']; exact r1
  let u3 := exec (Op.len 21 20).instr u2
  have e3r : ∀ r', u3.regs r' =
      if r' = 21 then .num ((toBits x).length : Int) else u2.regs r' := by
    intro r'; simp [u3, Op.instr, exec, State.next, State.cells?, setReg, e2r, e2h]
  have e3h : u3.heap = u2.heap := by
    simp [u3, Op.instr, exec, State.next, State.cells?, e2r, e2h]
  have e3s : u3.steps = u2.steps + 1 := by
    simp [u3, Op.instr, exec, State.next, State.cells?, e2r, e2h]
  have e3st : u3.status = .running := by
    simp [u3, Op.instr, exec, State.next, State.cells?, e2r, e2h, e2st]
  let u4 := exec (Op.const 5 0).instr u3
  have e4r : ∀ r', u4.regs r' = if r' = 5 then .num 0 else u3.regs r' := by
    intro r'; simp [u4, Op.instr, exec, State.next, setReg]
  have e4h : u4.heap = s.heap ++ [toBits x] := by
    simp [u4, Op.instr, exec, State.next, e3h, e2h, u1]
  have e4s : u4.steps = s.steps + 4 + 2 * (toBits x).length := by
    simp [u4, Op.instr, exec, State.next, e3s, e2s, u1, s1]; omega
  have e4st : u4.status = .running := by simp [u4, Op.instr, exec, State.next, e3st]
  -- what `u4` keeps of `s`
  have hu1h : u1.heap = s.heap := by simp [u1, Op.instr, exec, State.next]
  have keep : ∀ r', r' ≠ 20 → r' ≠ 21 → r' ≠ 5 → r' ≠ 25 → u4.regs r' = s.regs r' := by
    intro r' a1 a2 a3 a4
    simp only [e4r, e3r, e2r, a1, a2, a3, ite_false]
    exact f1 r' (by simp [a4])
  have hlt := h.lt
  have hR : RowAt w R P r u4 := ⟨e4st, by rw [keep 17 (by decide) (by decide) (by decide)
    (by decide), h.r17], by rw [keep 23 (by decide) (by decide) (by decide) (by decide), h.r23],
    by rw [keep 24 (by decide) (by decide) (by decide) (by decide), h.r24],
    by rw [e4h]; simp; omega,
    by rw [e4h, List.getElem?_append_left hlt, h.row],
    by rw [keep 19 (by decide) (by decide) (by decide) (by decide), h.r19]⟩
  have h20 : u4.regs 20 = .vec s.heap.length := by
    simp [e4r, e3r, e2r, hu1h]
  have hbits : u4.heap[s.heap.length]? = some (toBits x) := by rw [e4h]; simp
  have h21 : u4.regs 21 = .num ((toBits x).length : Int) := by
    simp [e4r, e3r]
  obtain ⟨t5, b5, h5r, h5i, h5f, -, h5s⟩ := copyBits_spec (by omega) hR h20 hbits
    (by omega) (by simp [e4r]) h21
  obtain ⟨t6, b6, h6r, h6f, -, h6s⟩ := pad_spec hB (by omega) h5r h5i
  refine ⟨t6, Big.block_cons b1 (Big.block_cons (Big.block_cons (Big.op _ _ ?_)
    (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_)
      (Big.block_cons b5 (Big.block_cons b6 (Big.skip _)))))) (Big.skip _)), ?_, ?_, ?_⟩
  · exact e2st
  · exact e3st
  · exact e4st
  · rw [digits_eq w x hx, ← List.append_assoc,
      show r - (toBits x).length - (w - (toBits x).length) = r - w by omega] at *
    exact h6r
  · intro r' a1 a2 a3 a4 a5 a6
    rw [h6f r' a1 a5, h5f r' a1 a4 a5, keep r' a2 a3 a5 a6]
  · omega

/-- `divide` from `left = L` and `count = fden = D`: it counts `left` down to 0
and adds 1 to `c` once for every `D`, so `c` ends at the quotient. -/
theorem divide_spec (s : State) (L D : Nat) (hD : 1 ≤ D) (hs : s.status = .running)
    (hl : s.regs 10 = .num (L : Int)) (hc : s.regs 11 = .num (D : Int))
    (hd : s.regs 15 = .num (D : Int)) (hq : s.regs 16 = .num 0) (hz : s.regs 1 = .num 0) :
    ∃ t, Big divide s t ∧ t.status = .running ∧
      (∃ q r, L = D * q + r ∧ r < D ∧ t.regs 16 = .num (q : Int)) ∧
      Frame s t [10, 11, 16] ∧ t.steps ≤ s.steps + L * (6 + 1) + 1 := by
  obtain ⟨t, ht, ⟨h1, -, -, h4, -, q, r, h6, h7, -, h9⟩, hts⟩ := loop_spec (k := 10) (z := 1)
    (body := [.op (.dec 10), .op (.dec 11),
      .ite (.eq 11 1) (Stmt.block [.op (.copy 11 15), .op (.inc 16)]) .skip])
    (fun i u => u.status = .running ∧ u.regs 10 = .num (i : Int) ∧ u.regs 1 = .num 0 ∧
      Frame s u [10, 11, 16] ∧ i ≤ L ∧ ∃ q r, L - i = D * q + r ∧ r < D ∧
        u.regs 11 = .num ((D - r : Nat) : Int) ∧ u.regs 16 = .num (q : Int)) 6
    (fun i u h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun i u h => h)
    (by
      intro i u ⟨hu1, hu2, hu3, hu4, hu5, q, r, hu6, hu7, hu8, hu9⟩
      have h15 : u.regs 15 = .num (D : Int) := by rw [hu4 15 (by decide), hd]
      by_cases hr : r + 1 = D
      · refine ⟨_, Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_)
          (Big.block_cons (Big.ite_eq_true (m := 0) (n := 0) ?_ ?_ rfl
            (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_) (Big.skip _))))
            (Big.skip _))), ⟨?_, ?_, ?_, ?_, by omega, q + 1, 0, ?_, by omega, ?_, ?_⟩, ?_⟩
        all_goals simp [exec, State.next, setReg, Op.instr, hu1, hu2, hu3, hu8, hu9, h15]
        all_goals try omega
        · intro r' hr'; simp at hr'
          simp [setReg, hr'.1, hr'.2.1, hr'.2.2, hu4 r' (by simp [hr'.1, hr'.2.1, hr'.2.2])]
        · rw [Nat.mul_succ]; omega
      · refine ⟨_, Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_)
          (Big.block_cons (Big.ite_eq_false (m := ((D - r : Nat) : Int) - 1) (n := 0) ?_ ?_
            (by omega) (Big.skip _)) (Big.skip _))),
            ⟨?_, ?_, ?_, ?_, by omega, q, r + 1, ?_, by omega, ?_, ?_⟩, ?_⟩
        all_goals try simp [exec, State.next, setReg, Op.instr, hu1, hu2, hu3, hu8, hu9, h15]
        all_goals try omega
        intro r' hr'; simp at hr'
        simp [setReg, hr'.1, hr'.2.1, hu4 r' (by simp [hr'.1, hr'.2.1, hr'.2.2])])
    L s ⟨hs, hl, hz, Frame.refl _ _, Nat.le_refl _, 0, 0, by simp, by omega, by simpa using hc,
      by simpa using hq⟩
  exact ⟨t, ht, h1, ⟨q, r, by omega, h7, h9⟩, h4, hts⟩

/-- `add-four-k`: `size := size + 4 k`. -/
theorem addFourK_spec (s : State) (K : Nat) (v : Int) (hs : s.status = .running)
    (hk : s.regs 7 = .num (K : Int)) (hz : s.regs 1 = .num 0) (hx : s.regs 18 = .num v) :
    ∃ t, Big addFourK s t ∧ t.status = .running ∧ t.regs 7 = .num 0 ∧
      t.regs 18 = .num (v + K * 4) ∧ Frame s t [7, 18] ∧ t.steps ≤ s.steps + K * (4 + 3) + 1 := by
  obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := countLoop_spec 7 18 [] (List.replicate 4 (.op (.inc 18)))
    4 4 s (by decide) (by decide)
    (fun u w _ hu hx => by
      obtain ⟨t, ht, h1, h2, h3, h4⟩ := incs_spec 18 4 u w hu hx
      exact ⟨t, ht, h1, h2, h3, by omega⟩) K v hs hk hz hx
  exact ⟨t, ht, h1, h2, h3, h4, h5⟩

/-- `Frame.mono` for a list that holds the other. -/
theorem Frame.sub {s t : State} {l l' : List Reg} (h : Frame s t l) (hl : l ⊆ l') :
    Frame s t l' := Frame.mono h (fun _ hr => hl hr)

/-- The registers that building the row changes. -/
def buildRegs : List Reg := [5, 7, 10, 11, 16, 17, 18, 19, 20, 21, 22, 24, 25]

/-- The row for a good pair (a, b): the program finds c and the width, and
writes the row. -/
theorem build_spec (s : State) (n a b : Nat) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hg : Good n a b) (hs : s.status = .running) (hz : s.regs 1 = .num 0)
    (hh : Holds n a b s) (h16 : s.regs 16 = .num 0) (h18 : s.regs 18 = .num 0)
    (h23 : s.regs 23 = .num 1) :
    ∃ t, Big (Stmt.block build) s t ∧ t.status = .running ∧
      (∃ w c, Splits n a b c ∧ a < 2 ^ w ∧ b < 2 ^ w ∧ c < 2 ^ w ∧
        ∃ R, t.regs 24 = .vec R ∧ t.heap[R]? = some (witness w a b c)) ∧
      t.steps ≤ s.steps + 52 * (n * a * b) + 33 := by
  obtain ⟨h12, h13, h14, h15⟩ := hh
  obtain ⟨hlt, hmod⟩ := hg
  have hD1 : 1 ≤ 4 * a * b - (n * a + n * b) := by omega
  -- `left := fnum`, `count := fden`, `divide`
  obtain ⟨b1, r1, k1, f1, s1⟩ := copy_run 10 14 s hs
  obtain ⟨b2, r2, k2, f2, s2⟩ := copy_run 11 15 _ r1
  obtain ⟨t3, b3, r3, ⟨q, rr, hq1, hq2, hq3⟩, f3, s3⟩ := divide_spec _ (n * a * b)
    (4 * a * b - (n * a + n * b)) hD1 r2
    (by rw [f2 10 (by decide), k1, h14]) (by rw [k2, f1 15 (by decide), h15])
    (by rw [f2 15 (by decide), f1 15 (by decide), h15])
    (by rw [f2 16 (by decide), f1 16 (by decide), h16])
    (by rw [f2 1 (by decide), f1 1 (by decide), hz])
  have F3 : Frame s t3 buildRegs := Frame.trans (Frame.sub f1 (by decide))
    (Frame.trans (Frame.sub f2 (by decide)) (Frame.sub f3 (by decide)))
  -- c is the quotient
  have hr0 : rr = 0 := by
    have : n * a * b % (4 * a * b - (n * a + n * b)) = rr := by
      rw [hq1, Nat.mul_add_mod, Nat.mod_eq_of_lt hq2]
    omega
  subst hr0
  have hsplit : Splits n a b q := splits_of_mul (by omega) (by omega) (by omega) hlt (by omega)
  have hqN : q ≤ n * a * b := by
    rw [hq1, Nat.add_zero]; exact Nat.le_mul_of_pos_left q (by omega)
  obtain ⟨haN, hbN⟩ := three_le hn ha hb
  -- the width
  have hNw : n * a * b < 2 ^ (toBits (n * a * b)).length := lt_two_pow_toBits_length _
  have hwN : (toBits (n * a * b)).length ≤ n * a * b :=
    toBits_length_le_iff.2 Nat.lt_two_pow_self
  have g14 : t3.regs 14 = .num ((n * a * b : Nat) : Int) := by
    rw [F3 14 (by decide), h14]
  generalize hN : n * a * b = N at hqN haN hbN hNw hwN g14
  generalize hw : (toBits N).length = w at hNw hwN
  let u4 := exec (Op.toBits 20 14).instr t3
  have e4r : ∀ r', u4.regs r' = if r' = 20 then .vec t3.heap.length else t3.regs r' := by
    intro r'; simp [u4, Op.instr, exec, State.next, setReg, g14]
  have e4h : u4.heap = t3.heap ++ [toBits N] := by
    simp [u4, Op.instr, exec, State.next, g14]
  have e4s : u4.steps = t3.steps + (1 + 2 * w) := by
    simp [u4, Op.instr, exec, State.next, g14, hw]
  have e4st : u4.status = .running := by
    simp [u4, Op.instr, exec, State.next, g14]; exact r3
  let u5 := exec (Op.len 17 20).instr u4
  have e5r : ∀ r', u5.regs r' = if r' = 17 then .num (w : Int) else u4.regs r' := by
    intro r'; simp [u5, Op.instr, exec, State.next, State.cells?, setReg, e4r, e4h, hw]
  have e5h : u5.heap = u4.heap := by
    simp [u5, Op.instr, exec, State.next, State.cells?, e4r, e4h]
  have e5s : u5.steps = u4.steps + 1 := by
    simp [u5, Op.instr, exec, State.next, State.cells?, e4r, e4h]
  have e5st : u5.status = .running := by
    simp [u5, Op.instr, exec, State.next, State.cells?, e4r, e4h, e4st]
  have F5 : Frame t3 u5 [17, 20] := by
    intro r' hr'; simp at hr'; simp [e5r, e4r, hr'.1, hr'.2]
  -- `k := w`, `add-four-k`, `size := size + 1`
  obtain ⟨b6, r6, k6, f6, s6⟩ := copy_run 7 17 u5 e5st
  obtain ⟨t7, b7, r7, -, k7, f7, s7⟩ := addFourK_spec _ w 0 r6 (by rw [k6, e5r]; simp)
    (by rw [f6 1 (by decide), F5 1 (by decide), F3 1 (by decide), hz])
    (by rw [f6 18 (by decide), F5 18 (by decide), f3 18 (by decide), f2 18 (by decide),
      f1 18 (by decide), h18])
  obtain ⟨t8, b8, r8, k8, f8, s8⟩ := incs_spec 18 1 t7 _ r7 k7
  have k8' : t8.regs 18 = .num ((4 * w + 1 : Nat) : Int) := by rw [k8]; congr 1; omega
  -- `answer := (make-vector size 0)`, `pos := 0`
  let u9 := exec (Op.mkvec 24 18).instr t8
  have e9r : ∀ r', u9.regs r' = if r' = 24 then .vec t8.heap.length else t8.regs r' := by
    intro r'; simp [u9, Op.instr, exec, State.next, setReg, k8', -Int.natCast_add, -Int.natCast_mul]
  have e9h : u9.heap = t8.heap ++ [List.replicate (4 * w + 1) false] := by
    simp [u9, Op.instr, exec, State.next, k8', -Int.natCast_add, -Int.natCast_mul]
  have e9s : u9.steps = t8.steps + (1 + 2 * (4 * w + 1)) := by
    simp [u9, Op.instr, exec, State.next, k8', -Int.natCast_add, -Int.natCast_mul]
  have e9st : u9.status = .running := by
    simp [u9, Op.instr, exec, State.next, k8', -Int.natCast_add, -Int.natCast_mul]; exact r8
  obtain ⟨b10, r10, k10, f10, s10⟩ := const_run 19 0 u9 e9st
  have F10 : Frame u5 (exec (Op.const 19 0).instr u9) [7, 18, 24, 19] := by
    intro r' hr'; simp at hr'
    rw [f10 r' (by simp [hr']), e9r]
    simp only [hr'.2.2.1, ite_false]
    rw [f8 r' (by simp [hr']), f7 r' (by simp [hr']), f6 r' (by simp [hr'])]
  have hR0 : RowAt w t8.heap.length [] (4 * w + 1) (exec (Op.const 19 0).instr u9) :=
    ⟨r10, by rw [F10 17 (by decide), e5r]; simp,
      by rw [F10 23 (by decide), F5 23 (by decide), F3 23 (by decide), h23],
      by rw [f10 24 (by decide), e9r]; simp,
      by rw [show (exec (Op.const 19 0).instr u9).heap = u9.heap by
          simp [Op.instr, exec, State.next], e9h]; simp,
      by rw [show (exec (Op.const 19 0).instr u9).heap = u9.heap by
          simp [Op.instr, exec, State.next], e9h]; simp,
      by rw [k10]; rfl⟩
  -- `ones`, then skip the 0
  obtain ⟨t11, b11, h11, f11, -, s11⟩ := ones_spec hR0
  obtain ⟨t12, b12, h12', f12, -, s12⟩ := skip_step
    (show RowAt w t8.heap.length (List.replicate w true) (3 * w + 1) t11 from h11)
  have F12 : Frame s t12 buildRegs := by
    refine Frame.trans F3 (Frame.trans (Frame.sub F5 (by decide)) (Frame.trans
      (Frame.sub F10 (by decide)) (Frame.trans (fun r' hr' => f11 r' ?_)
        (fun r' hr' => f12 r' ?_))))
    all_goals (intro h; subst h; exact hr' (by decide))
  have g16 : t12.regs 16 = .num (q : Int) := by
    rw [f12 16 (by decide), f11 16 (by decide), F10 16 (by decide), F5 16 (by decide), hq3]
  -- the three numbers
  obtain ⟨t13, b13, h13', f13, s13⟩ := putField_spec 12 a
    (by rw [F12 12 (by decide), h12]) (by omega) (by omega) h12'
  obtain ⟨t14, b14, h14', f14, s14⟩ := putField_spec 13 b
    (by rw [f13 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      F12 13 (by decide), h13]) (by omega) (by omega) h13'
  obtain ⟨t15, b15, h15', -, s15⟩ := putField_spec 16 q
    (by rw [f14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      f13 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g16])
    (by omega) (by omega) h14'
  refine ⟨t15, ?_, h15'.status, ⟨w, q, hsplit, by omega, by omega, by omega,
    t8.heap.length, h15'.r24, ?_⟩, ?_⟩
  · simp only [build]
    exact Big.block_cons b1 (Big.block_cons b2 (Big.block_cons b3 (Big.block_cons
      (Big.op _ _ e4st) (Big.block_cons (Big.op _ _ e5st) (Big.block_cons b6 (Big.block_cons b7
        (Big.block_cons b8 (Big.block_cons (Big.op _ _ e9st) (Big.block_cons b10
          (Big.block_cons b11 (Big.block_cons b12 (Big.block_cons b13 (Big.block_cons b14
            (Big.block_cons b15 (Big.skip _)))))))))))))))
  · have := h15'.row
    rw [show 3 * w - w - w - w = 0 by omega] at this
    rw [this]; simp [witness]
  · have : (exec (Op.copy 7 17).instr u5).steps = u5.steps + 1 := s6
    have h10s : (exec (Op.const 19 0).instr u9).steps = u9.steps + 1 := s10
    have hw' : w ≤ n * a * b := by omega
    have := Nat.mul_le_mul_left 45 hw'
    omega


/-! ## The whole run -/

/-- The state after the definitions, and what it holds. -/
theorem defs_spec (x : Nat) : ∃ t, Big (Stmt.block defs) (init x) t ∧ t.status = .running ∧
    t.steps = 24 ∧ t.regs 0 = .num ((x + 1 : Nat) : Int) ∧ t.regs 1 = .num 0 ∧
    t.regs 2 = .num ((x + 1 : Nat) : Int) ∧ t.regs 4 = .num 0 ∧
    t.regs 5 = .num ((x + 1 : Nat) : Int) ∧ t.regs 12 = .num 0 ∧ t.regs 16 = .num 0 ∧
    t.regs 18 = .num 0 ∧ t.regs 23 = .num 1 := by
  refine ⟨?t, ?big, ?facts⟩
  case big =>
    simp only [defs]
    repeat' first
      | exact Big.skip _
      | (apply Big.op; simp [Op.instr, exec, State.next, init, numInit, State.init])
      | apply Big.block_cons
  case facts => simp [Op.instr, exec, State.next, setReg, init, numInit, State.init, numRegs]

/-- The search's step count, as a polynomial in n. -/
theorem total_eq (n : Nat) :
    24 + (n * (1 + (n * (2 + 3) + 1) + 3) + 1) +
      (n * (2 * n * n * (roundCost n (2 * n * n) + 1) + 4 + 1) + 1) + 1 + 1 =
    40 * n ^ 7 + 64 * n ^ 6 + 28 * n ^ 5 + 24 * n ^ 4 + 38 * n ^ 3 + 5 * n ^ 2 + 10 * n + 28 := by
  unfold roundCost; grind

/-- `n·a·b ≤ 2n⁴` in the search's range. -/
theorem nab_le {n a b : Nat} (ha : a ≤ n) (hb : b ≤ 2 * n * n) : n * a * b ≤ 2 * n ^ 4 := by
  have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl n) ha) hb
  have e : n * n * (2 * n * n) = 2 * n ^ 4 := by grind
  omega

/-- The reference program answers every input `x`, for the number n = x + 1, in
at most `40 n⁷ + 64 n⁶ + 28 n⁵ + 128 n⁴ + 38 n³ + 5 n² + 10 n + 100` steps. -/
theorem reference_spec (x : Nat) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤
        40 * (x + 1) ^ 7 + 64 * (x + 1) ^ 6 + 28 * (x + 1) ^ 5 + 128 * (x + 1) ^ 4 +
          38 * (x + 1) ^ 3 + 5 * (x + 1) ^ 2 + 10 * (x + 1) + 100 ∧
      Correct x (run reference.code f (init x)) := by
  obtain ⟨t0, b0, r0, s0, g0, g1, g2, g4, g5, g12, g16, g18, g23⟩ := defs_spec x
  -- `bmax := 2 n n`
  obtain ⟨t1, b1, r1, -, k14, f1, s1⟩ := makeB_spec t0 (x + 1) (x + 1) 0 r0 g0 g5 g1 g4
  have hB : (0 : Int) + ((x + 1 : Nat) : Int) * (((x + 1 : Nat) : Int) * 2) =
      ((2 * (x + 1) * (x + 1) : Nat) : Int) := by push_cast; grind
  rw [hB] at k14
  -- the search
  obtain ⟨t2, b2, r2, h2, f2, s2⟩ := tryA_spec t1 (x + 1) (2 * (x + 1) * (x + 1)) (by omega) r1
    (by rw [f1 0 (by decide), g0]) (by rw [f1 1 (by decide), g1])
    (by rw [f1 2 (by decide), g2]) k14 (by rw [f1 12 (by decide), g12])
  have z1 : t2.regs 1 = .num 0 := by rw [f2 1 (by decide), f1 1 (by decide), g1]
  have z16 : t2.regs 16 = .num 0 := by rw [f2 16 (by decide), f1 16 (by decide), g16]
  have z18 : t2.regs 18 = .num 0 := by rw [f2 18 (by decide), f1 18 (by decide), g18]
  have z23 : t2.regs 23 = .num 1 := by rw [f2 23 (by decide), f1 23 (by decide), g23]
  have hsearch := total_eq (x + 1)
  have hq := representable_iff (n := x + 1) (by omega)
  rcases h2 with ⟨h12, hno⟩ | ⟨a, b, ha1, han, hb1, hbB, hg, hh⟩
  · -- no good pair: the empty row
    have hr3 : (exec (Op.mkvec 24 1).instr (tick t2 1)).status = .running := by
      simp [Op.instr, exec, State.next, z1, r2]
    have bf : Big final t2 (exec (Op.mkvec 24 1).instr (tick t2 1)) :=
      Big.ite_eq_true h12 z1 rfl (Big.op _ _ hr3)
    obtain ⟨b4, r4, k4, -, s4⟩ := copy_run 0 24 _ hr3
    have hb : Big reference.main (init x)
        (exec (Op.copy 0 24).instr (exec (Op.mkvec 24 1).instr (tick t2 1))) := by
      rw [reference_main]
      exact Big.seq (Big.block_append b0 (Big.block_cons b1 (Big.block_cons b2
        (Big.block_cons bf (Big.skip _))))) b4
    obtain ⟨f, hf, hfs, hfr, hfh, -, -⟩ := Program.run hb rfl rfl
    refine ⟨f, hf, ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [hfs, s4]
      have : (exec (Op.mkvec 24 1).instr (tick t2 1)).steps = t2.steps + 2 := by
        simp [Op.instr, exec, State.next, z1]
      omega
    · intro hrep
      obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := hq.1 hrep
      exact hno ⟨a', b', h3, h4, ⟨by omega, h2⟩, h5⟩
    · unfold answerRow
      rw [hfr, hfh, k4]
      simp [Op.instr, exec, State.next, setReg, z1]
  · -- a good pair: the row
    obtain ⟨t3, b3, r3, ⟨w, c, hsp, haw, hbw, hcw, R, h24, hrow⟩, s3⟩ :=
      build_spec (tick t2 1) (x + 1) a b (by omega) ha1 hb1 hg (by simpa using r2) z1 hh z16 z18 z23
    have h12 := hh.1
    have bf : Big final t2 (tick t3 1) := Big.ite_eq_false h12 z1 (by omega) b3
    obtain ⟨b4, r4, k4, -, s4⟩ := copy_run 0 24 (tick t3 1) (by simpa using r3)
    have hb : Big reference.main (init x) (exec (Op.copy 0 24).instr (tick t3 1)) := by
      rw [reference_main]
      exact Big.seq (Big.block_append b0 (Big.block_cons b1 (Big.block_cons b2
        (Big.block_cons bf (Big.skip _))))) b4
    obtain ⟨f, hf, hfs, hfr, hfh, -, -⟩ := Program.run hb rfl rfl
    refine ⟨f, hf, ?_, Or.inl ⟨w, a, b, c, hsp, haw, hbw, hcw, ?_⟩⟩
    · rw [hfs, s4]
      have hN := nab_le han hbB
      simp only [tick_steps] at s3 ⊢
      omega
    · unfold answerRow
      rw [hfr, hfh, k4]
      simp [h24, hrow, exec, Op.instr, State.next]

end BetterBound.Problems.ErdosStraus
