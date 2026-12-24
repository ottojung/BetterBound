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

theorem le_mul_of_pos {a b : Nat} (hb : 0 < b) : a ≤ a * b := by
  have := Nat.mul_le_mul_left a hb
  simpa using this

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
  [.op (.const 1 0), .op (.copy 2 0), .op (.const 3 0), .op (.const 4 0), .op (.copy 5 0)] ++
    (List.range 17).map (fun r => .op (.const (r + 6) 0)) ++
    [.op (.const 23 1), .op (.const 24 0)]

theorem reference_main :
    reference.main = .seq (Stmt.block (defs ++ [makeB, tryA, final])) (.op (.copy 0 24)) := by
  decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

end BetterBound.Problems.ErdosStraus
