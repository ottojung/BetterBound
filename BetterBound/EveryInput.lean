import BetterBound.Scheme
import BetterBound.Encoding
import BetterBound.Problems.Inputs

/-!
# Checking a program by running it on every input

Some problems have only a few hundred or a few thousand possible inputs. For
those, running a program on every one of them settles everything: whether it is
always right, and its exact average. Then a program needs no proof of its own.
This file has the run that does it, written so that Lean's kernel computes it
quickly, and the theorem that it says the same as the machine
(`Listing.passes_spec`). It uses only Lean's core library.

`Listing` lists a problem's inputs with the right answer to each.
`l.passes p rounds num den` runs `p` on all of them. It is `true` only if every run
halts with the right answer and the steps, added up over all inputs, are at most
`num / den` times the number of inputs.

The run follows the program's statement (`Lang.Stmt`), not its machine code.
`Run.eval c again next` says what is left to compute after `c`: `next` if `c`
reaches its end, `again` if it calls the procedure it is in. The data is kept in
one number, because the kernel computes with large numbers directly and slowly
with everything else:

* digit `r` of that number, in base 2^64, holds register `r`: the whole number
  `x` as `x + 2^62`, and a reference to vector `id` as `2^63 + id`;
* the digits from `n` on, where `n` is the number of registers, are the steps;
* the vectors are a list of pairs, a length and the number its bits spell.

A number of 2^62 or more, or below -2^62, does not fit. A program that reaches one
fails this check, and needs a proof of its own.

`Listing.accepts` adds the other rules a program must keep. With it, a problem that
lists its inputs (`Listing.Covers`, in `BetterBound.Problems.Certify`) has a
one-line certificate for any program:

    everyInput.certify program 100 (by decide +kernel)

The tool `bb-prove` writes that certificate for a program submitted without a proof.
-/

namespace BetterBound

open Lang

/-! ## Inputs and answers -/

/-- What a program is given or returns: a number, or a row of bits. -/
inductive Datum where
  | num (n : Nat)
  | row (bits : List Bool)
  deriving DecidableEq, Repr

/-- The machine at the start of a run on an input. -/
def Datum.init : Datum → State
  | .num n => Problems.numInit n
  | .row bits => Problems.rowInit bits

/-- Register 0 holds this number, or refers to this row. -/
def Datum.isAnswer : Datum → State → Prop
  | .num n, s => s.regs 0 = .num n
  | .row bits, s => Problems.answerRow s = some bits

/-- The answer to a yes-or-no question, listed as 1 or 0. -/
theorem Datum.answers {q : Prop} [Decidable q] {s : State}
    (h : (Datum.num (if q then 1 else 0)).isAnswer s) : Problems.answers q s := by
  rw [Problems.answers_iff_of_decide]
  by_cases hq : q <;> simpa [Datum.isAnswer, hq] using h

/-- All of a problem's inputs, each with its one right answer. -/
structure Listing where
  /-- How many inputs there are. They are numbered from 0. -/
  count : Nat
  input : Nat → Datum
  answer : Nat → Datum

/-! ## Digits of a number in any base -/

namespace Run

/-- Digit `r` of `R` in base `B`. -/
def digit (B R r : Nat) : Nat := Nat.mod (Nat.div R (Nat.pow B r)) B

/-- `R` with digit `r` changed to `v`. -/
def change (B R r v : Nat) : Nat :=
  Nat.add (Nat.sub R (Nat.mul (digit B R r) (Nat.pow B r))) (Nat.mul v (Nat.pow B r))

theorem digit_eq (B R r : Nat) : digit B R r = R / B ^ r % B := rfl

/-- `R` is its digits below `r`, digit `r`, and what is above. -/
theorem split (B R r : Nat) :
    R = R % B ^ r + digit B R r * B ^ r + R / B ^ (r + 1) * B ^ (r + 1) := by
  have h1 := Nat.div_add_mod R (B ^ r)
  have h2 := Nat.div_add_mod (R / B ^ r) B
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h2
  rw [digit_eq]
  calc R = B ^ r * (R / B ^ r) + R % B ^ r := h1.symm
    _ = B ^ r * (B * (R / B ^ (r + 1)) + R / B ^ r % B) + R % B ^ r := by rw [h2]
    _ = _ := by
      rw [Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (B ^ r) (R / B ^ r % B),
        Nat.mul_comm (B ^ r * B)]
      omega

theorem change_eq (B R r v : Nat) :
    change B R r v = R % B ^ r + v * B ^ r + R / B ^ (r + 1) * B ^ (r + 1) := by
  have h := split B R r
  change R - digit B R r * B ^ r + v * B ^ r = _
  generalize digit B R r * B ^ r = d at *
  generalize R / B ^ (r + 1) * B ^ (r + 1) = u at *
  generalize R % B ^ r = l at *
  omega

section
variable {B R r v : Nat} (hB : 0 < B) (hv : v < B)
include hB hv

theorem change_low_lt : R % B ^ r + v * B ^ r < B ^ (r + 1) := by
  have h : R % B ^ r < B ^ r := Nat.mod_lt _ (Nat.pow_pos hB)
  calc R % B ^ r + v * B ^ r < B ^ r + v * B ^ r := by omega
    _ = (v + 1) * B ^ r := by rw [Nat.succ_mul, Nat.add_comm]
    _ ≤ B * B ^ r := Nat.mul_le_mul_right _ hv
    _ = B ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem change_div_succ : change B R r v / B ^ (r + 1) = R / B ^ (r + 1) := by
  rw [change_eq, Nat.add_mul_div_right _ _ (Nat.pow_pos hB),
    Nat.div_eq_of_lt (change_low_lt hB hv), Nat.zero_add]

/-- Changing digit `r` leaves everything from a higher place on. -/
theorem change_div {q : Nat} (h : r < q) : change B R r v / B ^ q = R / B ^ q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Nat.add_right_comm, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    change_div_succ hB hv]

omit hv in
theorem change_div_self :
    change B R r v / B ^ r = v + R / B ^ (r + 1) * B := by
  rw [change_eq, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm _ (B ^ r) B,
    Nat.add_assoc, ← Nat.add_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos hB),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos hB)), Nat.zero_add]

theorem digit_change_self : digit B (change B R r v) r = v := by
  rw [digit_eq, change_div_self hB, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem digit_change_ne {q : Nat} (h : q ≠ r) :
    digit B (change B R r v) q = digit B R q := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · -- the digits below `r` are those of `R % B ^ r`
    have low : ∀ X : Nat, X / B ^ q % B = X % B ^ r / B ^ q % B := by
      intro X
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      have e : B ^ (q + k + 1) = B ^ q * (B * B ^ k) := by
        rw [Nat.add_assoc, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (B ^ k)]
      rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    rw [digit_eq, digit_eq, low, low R]
    congr 2
    rw [change_eq, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm _ (B ^ r) B,
      Nat.add_assoc, ← Nat.add_mul, Nat.add_mul_mod_self_right, Nat.mod_mod]
  · rw [digit_eq, digit_eq, change_div hB hv h]

end

/-- Adding above place `n` leaves the digits below it. -/
theorem digit_add {B n r : Nat} (hB : 0 < B) (h : r < n) (R c : Nat) :
    digit B (R + c * B ^ n) r = digit B R r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have e : c * B ^ (r + k + 1) = c * B ^ k * B * B ^ r := by
    rw [Nat.add_assoc, Nat.pow_add, Nat.pow_succ]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [digit_eq, digit_eq, e, Nat.add_mul_div_right _ _ (Nat.pow_pos hB),
    Nat.add_mul_mod_self_right]

theorem div_add {B n : Nat} (hB : 0 < B) (R c : Nat) :
    (R + c * B ^ n) / B ^ n = R / B ^ n + c := Nat.add_mul_div_right _ _ (Nat.pow_pos hB)

theorem digit_lt {B : Nat} (hB : 0 < B) (R r : Nat) : digit B R r < B := Nat.mod_lt _ hB

-- The proofs below use only the lemmas above.
attribute [irreducible] digit change

/-! ## The run -/

/-- Pass on the value of `n`, so that the kernel computes it once. -/
@[reducible] def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

@[simp] theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

/-- The base of the number that holds the registers and the steps: 2^64. -/
abbrev base : Nat := 18446744073709551616
/-- How the number 0 is held: 2^62. -/
abbrev zero : Nat := 4611686018427387904
/-- How a reference to vector 0 is held: 2^63. Every number is held below it. -/
abbrev refs : Nat := 9223372036854775808
/-- Half of `zero`: 0 and 1 are the two numbers held as twice this, rounded down. -/
abbrev half : Nat := 2305843009213693952

/-- The vectors: the length of each, and the number its bits spell. -/
abbrev Rows := List (Nat × Nat)

/-- What is left to compute, given the vectors and the number that holds the
registers and the steps: the steps at the end, or `none` if something is wrong. -/
abbrev Rest := Rows → Nat → Option Nat

/-- Row `i`. -/
def row : Rows → Nat → Option (Nat × Nat)
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => row l i

theorem row_eq (h : Rows) (i : Nat) : row h i = h[i]? := by
  induction h generalizing i with
  | nil => rfl
  | cons a l ih => cases i <;> simp [row, ih]

/-- Pay `c` steps. -/
def pay (n R c : Nat) : Nat := Nat.add R (Nat.mul c (Nat.pow base n))

/-- Put `v` in register `r` and pay `c` steps. -/
def put (n R r v c : Nat) : Nat := pay n (change base R r v) c

-- Each operation is a definition of its own, so that the kernel, on its way to one,
-- never has to copy the others.

def evalConst (n : Nat) (next : Rest) (d m : Nat) : Rest := fun h R =>
    force (put n R d (Nat.add zero m) 1) (next h)

def evalCopy (n : Nat) (next : Rest) (d r : Reg) : Rest := fun h R =>
    force (put n R d (digit base R r) 1) (next h)

def evalInc (n : Nat) (next : Rest) (r : Reg) : Rest := fun h R =>
    cond (Nat.ble refs (Nat.succ (digit base R r))) none
      (force (put n R r (Nat.succ (digit base R r)) 1) (next h))

def evalDec (n : Nat) (next : Rest) (r : Reg) : Rest := fun h R =>
    cond (Nat.ble refs (digit base R r)) none <| cond (Nat.beq (digit base R r) 0) none
      (force (put n R r (Nat.pred (digit base R r)) 1) (next h))

def evalMake (n : Nat) (next : Rest) (d r : Reg) : Rest := fun h R =>
    cond (Nat.ble refs (digit base R r)) none <| cond (Nat.ble zero (digit base R r))
      (cond (Nat.ble zero h.length) none <|
        force (Nat.sub (digit base R r) zero) fun m =>
        force (put n R d (Nat.add refs h.length) (Nat.succ (Nat.mul 2 m))) (next (h ++ [(m, 0)])))
      none

def evalRead (n : Nat) (next : Rest) (d v i : Reg) : Rest := fun h R =>
    cond (Nat.ble refs (digit base R v)) (cond (Nat.ble zero (digit base R i))
      (match row h (Nat.sub (digit base R v) refs) with
        | some (l, b) => force (Nat.sub (digit base R i) zero) fun i =>
          cond (Nat.ble (Nat.succ i) l)
            (force (put n R d (Nat.add zero (digit 2 b i)) 1) (next h)) none
        | none => none) none) none

def evalWrite (n : Nat) (next : Rest) (v i b : Reg) : Rest := fun h R =>
    cond (Nat.ble refs (digit base R v)) (cond (Nat.ble zero (digit base R i))
      -- the number stored must be 0 or 1
      (cond (Nat.beq (Nat.div (digit base R b) 2) half)
        (match row h (Nat.sub (digit base R v) refs) with
          | some (l, bs) => force (Nat.sub (digit base R i) zero) fun i =>
            cond (Nat.ble (Nat.succ i) l)
              (force (change 2 bs i (Nat.sub (digit base R b) zero)) fun bs =>
                force (pay n R 1) (next (h.set (Nat.sub (digit base R v) refs) (l, bs)))) none
          | none => none) none) none) none

def evalLength (n : Nat) (next : Rest) (d v : Reg) : Rest := fun h R =>
    cond (Nat.ble refs (digit base R v))
      (match row h (Nat.sub (digit base R v) refs) with
        | some (l, _) => force (put n R d (Nat.add zero l) 1) (next h)
        | none => none) none

def evalToNumber (n : Nat) (next : Rest) (d v : Reg) : Rest := fun h R =>
    cond (Nat.ble refs (digit base R v))
      (match row h (Nat.sub (digit base R v) refs) with
        | some (l, b) => cond (Nat.ble zero b) none
          (force (put n R d (Nat.add zero b) (Nat.succ (Nat.mul 2 l))) (next h))
        | none => none) none

def evalToVector (n : Nat) (next : Rest) (d r : Reg) : Rest := fun h R =>
    cond (Nat.ble refs (digit base R r)) none <| cond (Nat.ble zero (digit base R r))
      (cond (Nat.ble zero h.length) none <|
        force (Nat.sub (digit base R r) zero) fun m =>
        force (cond (Nat.beq m 0) 0 (Nat.succ (Nat.log2 m))) fun l =>
        force (put n R d (Nat.add refs h.length) (Nat.succ (Nat.mul 2 l))) (next (h ++ [(l, m)])))
      none

/-- One operation. -/
def evalOp (n : Nat) (o : Op) (next : Rest) : Rest :=
  match o with
  | .const d m => evalConst n next d m
  | .copy d r => evalCopy n next d r
  | .inc r => evalInc n next r
  | .dec r => evalDec n next r
  | .mkvec d r => evalMake n next d r
  | .read d v i => evalRead n next d v i
  | .write v i b => evalWrite n next v i b
  | .len d v => evalLength n next d v
  | .toNum d v => evalToNumber n next d v
  | .toBits d r => evalToVector n next d r

/-- One jump. -/
def jump (n : Nat) (next : Rest) : Rest := fun h R => force (pay n R 1) (next h)

/-- Compare two registers holding numbers: `yes` if they are equal, else `no`. -/
def compare (a b : Reg) (yes no : Rest) : Rest := fun h R =>
  cond (Nat.ble refs (Nat.lor (digit base R a) (digit base R b))) none
    (cond (Nat.beq (digit base R a) (digit base R b)) (yes h R) (no h R))

/-- What is left to compute after `c`, for a program with `n` registers, when a
procedure may call itself up to `rounds` times in a row. -/
noncomputable def eval (n rounds : Nat) (c : Stmt) : Rest → Rest → Rest :=
  Stmt.rec (motive := fun _ => Rest → Rest → Rest)
    (fun _ next => next)
    (fun o _ next => evalOp n o next)
    (fun _ _ a b again next => a again (b again next))
    (fun c _ _ t e again next =>
      match c with
      | .eq x y => compare x y (jump n (t again next)) (jump n (e again (jump n next)))
      | .ne x y => compare x y (jump n (e again next)) (jump n (t again (jump n next))))
    (fun _ b _ next => Nat.rec (fun _ _ => none) (fun _ again => b again next) rounds)
    (fun again _ => jump n again) c

/-- Every register is below `n`, and every literal fits. -/
def Op.fits (n : Nat) : Op → Bool
  | .const d m => Nat.blt d n && Nat.blt m zero
  | .inc r | .dec r => Nat.blt r n
  | .copy a b | .mkvec a b | .len a b | .toNum a b | .toBits a b => Nat.blt a n && Nat.blt b n
  | .read a b c | .write a b c => Nat.blt a n && (Nat.blt b n && Nat.blt c n)

def Stmt.fits (n : Nat) : Stmt → Bool
  | .skip | .again => true
  | .op o => Op.fits n o
  | .seq a b => Stmt.fits n a && Stmt.fits n b
  | .ite c t e =>
    (match c with | .eq x y | .ne x y => Nat.blt x n && Nat.blt y n) &&
      (Stmt.fits n t && Stmt.fits n e)
  | .fix b => Stmt.fits n b

/-! ## The run says what the machine does -/

/-- A register's value, and the digit that holds it. -/
def Holds (f : Nat) : Val → Prop
  | .num k => (f : Int) = k + zero ∧ f < refs
  | .vec id => f = refs + id ∧ f < base

/-- The machine state `s`, as the vectors `h` and the number `R`. -/
structure Rep (n : Nat) (h : Rows) (R : Nat) (s : State) : Prop where
  running : s.status = .running
  regs : ∀ r, r < n → Holds (digit base R r) (s.regs r)
  heap : s.heap = h.map fun x => Problems.digits x.1 x.2
  rows : ∀ x ∈ h, x.2 < 2 ^ x.1 ∧ x.1 < zero
  steps : R / base ^ n = s.steps

theorem base_pos : 0 < base := by decide

theorem Rep.pay {n : Nat} {h : Rows} {R : Nat} {s : State} (H : Rep n h R s) (c : Nat)
    {s' : State} (h1 : s'.status = .running) (h2 : s'.regs = s.regs) {h' : Rows}
    (h3 : s'.heap = h'.map fun x => Problems.digits x.1 x.2)
    (h4 : ∀ x ∈ h', x.2 < 2 ^ x.1 ∧ x.1 < zero) (h5 : s'.steps = s.steps + c) :
    Rep n h' (pay n R c) s' where
  running := h1
  regs r hr := by
    change Holds (digit base (R + c * base ^ n) r) _
    rw [digit_add base_pos hr, h2]; exact H.regs r hr
  heap := h3
  rows := h4
  steps := by
    change (R + c * base ^ n) / base ^ n = _
    rw [div_add base_pos, H.steps, h5]

theorem Rep.put {n : Nat} {h : Rows} {R : Nat} {s : State} (H : Rep n h R s) {d v c : Nat} {x : Val}
    (hd : d < n) (hx : Holds v x)
    {s' : State} (h1 : s'.status = .running) (h2 : s'.regs = setReg s.regs d x) {h' : Rows}
    (h3 : s'.heap = h'.map fun x => Problems.digits x.1 x.2)
    (h4 : ∀ x ∈ h', x.2 < 2 ^ x.1 ∧ x.1 < zero) (h5 : s'.steps = s.steps + c) :
    Rep n h' (put n R d v c) s' := by
  have hv : v < base := by
    cases x <;> simp only [Holds, base, zero, refs] at hx ⊢ <;> omega
  refine Rep.pay (n := n) (h := h) (s := { s with regs := setReg s.regs d x }) ?_ c h1 h2 h3 h4 h5
  refine ⟨H.running, fun r hr => ?_, H.heap, H.rows, ?_⟩
  · by_cases e : r = d
    · subst e; simpa [digit_change_self base_pos hv, setReg] using hx
    · simpa [digit_change_ne base_pos hv e, setReg, e] using H.regs r hr
  · rw [change_div base_pos hv hd]; exact H.steps

/-! ### Rows of bits -/

open Problems (digits)

theorem digits_getElem? (l b i : Nat) :
    (digits l b)[i]? = if i < l then some (decide (digit 2 b i = 1)) else none := by
  induction l generalizing b i with
  | zero => simp [digits]
  | succ l ih =>
    cases i with
    | zero => simp [digits, digit_eq]
    | succ i => simp [digits, ih, digit_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem digits_change (l b i v : Nat) (hv : v < 2) :
    digits l (change 2 b i v) = (digits l b).set i (decide (v = 1)) := by
  apply List.ext_getElem?
  intro j
  rw [digits_getElem?, List.getElem?_set, digits_getElem?, Problems.length_digits]
  by_cases e : i = j
  · subst e; simp [digit_change_self (by decide : 0 < 2) hv]
  · rw [digit_change_ne (by decide) hv (Ne.symm e)]; simp [e]

theorem change_lt {l b i v : Nat} (hv : v < 2) (hi : i < l) (hb : b < 2 ^ l) :
    change 2 b i v < 2 ^ l := by
  have h := change_div (B := 2) (R := b) (by decide) hv hi
  rw [Nat.div_eq_of_lt hb] at h
  exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))).mp h

theorem ofBits_digits {l b : Nat} (h : b < 2 ^ l) : ofBits (digits l b) = b := by
  induction l generalizing b with
  | zero => simp at h; subst h; rfl
  | succ l ih =>
    have := ih (b := b / 2) (by rw [Nat.pow_succ] at h; omega)
    simp only [digits, ofBits, this]
    rcases Nat.mod_two_eq_zero_or_one b with e | e <;> simp [e] <;> omega

theorem digits_ofBits (bs : List Bool) : digits bs.length (ofBits bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, digits, ofBits]
    cases b <;> simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, ih]

theorem digits_zero (l : Nat) : digits l 0 = List.replicate l false := by
  induction l with
  | zero => rfl
  | succ l ih => simp [digits, ih, List.replicate_succ]

/-- The number of binary digits of `m`. -/
def bitLength (m : Nat) : Nat := cond (Nat.beq m 0) 0 (Nat.succ (Nat.log2 m))

theorem bitLength_eq (m : Nat) : bitLength m = if m = 0 then 0 else Nat.log2 m + 1 := by
  cases m <;> rfl

theorem lt_bitLength (m : Nat) : m < 2 ^ bitLength m := by
  rw [bitLength_eq]; split
  · subst_vars; decide
  · exact Nat.lt_log2_self

theorem bitLength_half {m : Nat} (h : m ≠ 0) : bitLength m = bitLength (m / 2) + 1 := by
  rw [bitLength_eq, bitLength_eq, ite_eq_right h]
  congr 1
  rw [Nat.log2_def]
  by_cases h2 : 2 ≤ m
  · rw [ite_eq_left h2, ite_eq_right (by omega)]
  · rw [ite_eq_right h2, ite_eq_left (by omega)]

theorem toBitsAux_eq (fuel m : Nat) (h : m ≤ fuel) : toBitsAux fuel m = digits (bitLength m) m := by
  induction fuel generalizing m with
  | zero => have : m = 0 := by omega
            subst this; rfl
  | succ fuel ih =>
    by_cases h0 : m = 0
    · subst h0; rfl
    · rw [toBitsAux, ite_eq_right h0, bitLength_half h0, digits, ih _ (by omega)]

theorem toBits_eq (m : Nat) : toBits m = digits (bitLength m) m := toBitsAux_eq m m (Nat.le_refl m)

theorem bitLength_lt {m : Nat} (h : m < zero) : bitLength m < zero := by
  rw [bitLength_eq]; split
  · decide
  · rename_i h0
    have := (Nat.log2_lt h0 (k := 62)).mpr (Nat.lt_of_lt_of_le h (by simp [zero]))
    simp only [zero]; omega

/-! ### Operations -/

theorem cond_none {b : Bool} {x : Option Nat} {a : Nat} (h : cond b none x = some a) :
    b = false ∧ x = some a := by cases b <;> simp_all

theorem cond_else_none {b : Bool} {x : Option Nat} {a : Nat} (h : cond b x none = some a) :
    b = true ∧ x = some a := by cases b <;> simp_all

theorem ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  rcases Nat.lt_or_ge b a with h' | h'
  · exact h'
  · simp [Nat.ble_eq_true_of_le h'] at h

theorem Holds.num {f : Nat} {v : Val} (h : Holds f v) (hf : f < refs) :
    ∃ k : Int, v = .num k ∧ (f : Int) = k + zero := by
  cases v with
  | num k => exact ⟨k, rfl, h.1⟩
  | vec id => simp only [Holds, refs] at h hf; omega

theorem Holds.vec {f : Nat} {v : Val} (h : Holds f v) (hf : refs ≤ f) :
    v = .vec (f - refs) := by
  cases v with
  | num k => simp only [Holds, refs] at h hf; omega
  | vec id => rw [h.1, Nat.add_sub_cancel_left]

/-- A register that refers to row `i` of `h`. -/
theorem Rep.cells {n : Nat} {h : Rows} {R : Nat} {s : State} (H : Rep n h R s) {v l b : Nat}
    (hv : v < n) (h1 : refs ≤ digit base R v)
    (h2 : row h (Nat.sub (digit base R v) refs) = some (l, b)) :
    s.cells? v = some (digit base R v - refs, digits l b) ∧ b < 2 ^ l ∧ l < zero := by
  change row h (digit base R v - refs) = _ at h2
  rw [row_eq] at h2
  refine ⟨?_, H.rows (l, b) (List.mem_of_getElem? h2)⟩
  simp [State.cells?, (H.regs v hv).vec h1, H.heap, h2]

theorem div_op (a b : Nat) : Nat.div a b = a / b := rfl

theorem Holds.ofVec {id : Nat} (h : id < zero) : Holds (refs + id) (.vec id) := by
  refine ⟨rfl, ?_⟩; simp only [refs, zero, base] at *; omega

/-- The two numbers that fit a cell. -/
theorem bit_of_half {d : Nat} {v : Val} (h : d / 2 = half) (hv : Holds d v) :
    ∃ x : Int, v = .num x ∧ (x = 0 ∨ x = 1) ∧ d - zero < 2 ∧
      decide (x = 1) = decide (d - zero = 1) := by
  simp only [half] at h
  obtain ⟨x, rfl, hf⟩ := hv.num (by simp only [refs]; omega)
  simp only [zero] at *
  refine ⟨x, rfl, by omega, by omega, decide_eq_decide.mpr (by omega)⟩

set_option linter.unusedSimpArgs false in
/-- One operation: if the run goes on to a result, the machine's operation gives
a state that stands for the same data. -/
theorem evalOp_sound {n : Nat} {h : Rows} {R : Nat} {s : State} (H : Rep n h R s) {o : Op}
    (ho : Op.fits n o = true) {next : Rest} {a : Nat} (e : evalOp n o next h R = some a) :
    ∃ h' R', Rep n h' R' (exec o.instr s) ∧ next h' R' = some a := by
  have hblt : ∀ {a b : Nat}, Nat.blt a b = true → a < b := fun h => ble_true h
  cases o with
  | const d m =>
    simp only [Op.fits, Bool.and_eq_true] at ho
    simp only [evalOp, evalConst, evalCopy, evalInc, evalDec, evalMake, evalRead, evalWrite, evalLength, evalToNumber, evalToVector,
      force_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, div_op] at e
    refine ⟨_, _, H.put (x := .num m) (hblt ho.1) ?_ (by exact H.running) (by rfl) (by exact H.heap) H.rows (by rfl), e⟩
    have := hblt ho.2
    simp only [Holds, zero, refs] at *; omega
  | copy d r =>
    simp only [Op.fits, Bool.and_eq_true] at ho
    simp only [evalOp, evalConst, evalCopy, evalInc, evalDec, evalMake, evalRead, evalWrite, evalLength, evalToNumber, evalToVector,
      force_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, div_op] at e
    exact ⟨_, _, H.put (hblt ho.1) (H.regs r (hblt ho.2)) (by exact H.running) (by rfl) (by exact H.heap) H.rows (by rfl), e⟩
  | inc r =>
    simp only [evalOp, evalConst, evalCopy, evalInc, evalDec, evalMake, evalRead, evalWrite, evalLength, evalToNumber, evalToVector,
      force_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, div_op] at e
    obtain ⟨h1, e⟩ := cond_none e
    have h1 := ble_false h1
    obtain ⟨k, hk, hf⟩ := (H.regs r (hblt ho)).num (by omega)
    refine ⟨_, _, ?_, e⟩
    simp only [Op.instr, exec, hk]
    refine H.put (x := .num (k + 1)) (hblt ho) ?_ (by exact H.running) (by rfl) (by exact H.heap) H.rows (by rfl)
    simp only [Holds]; omega
  | dec r =>
    simp only [evalOp, evalConst, evalCopy, evalInc, evalDec, evalMake, evalRead, evalWrite, evalLength, evalToNumber, evalToVector,
      force_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, div_op] at e
    obtain ⟨h1, e⟩ := cond_none e
    obtain ⟨h2, e⟩ := cond_none e
    have h1 := ble_false h1
    have h2 : digit base R r ≠ 0 := by intro h; simp [h] at h2
    obtain ⟨k, hk, hf⟩ := (H.regs r (hblt ho)).num h1
    refine ⟨_, _, ?_, e⟩
    simp only [Op.instr, exec, hk]
    refine H.put (x := .num (k - 1)) (hblt ho) ?_ (by exact H.running) (by rfl) (by exact H.heap) H.rows (by rfl)
    simp only [Holds, Nat.pred_eq_sub_one]; omega
  | mkvec d r =>
    simp only [Op.fits, Bool.and_eq_true] at ho
    simp only [evalOp, evalConst, evalCopy, evalInc, evalDec, evalMake, evalRead, evalWrite, evalLength, evalToNumber, evalToVector,
      force_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, div_op] at e
    obtain ⟨h1, e⟩ := cond_none e
    obtain ⟨h2, e⟩ := cond_else_none e
    obtain ⟨h3, e⟩ := cond_none e
    have h1 := ble_false h1; have h2 := ble_true h2; have h3 := ble_false h3
    obtain ⟨k, hk, hf⟩ := (H.regs r (hblt ho.2)).num h1
    have hkn : k.toNat = digit base R r - zero := by omega
    refine ⟨_, _, ?_, e⟩
    simp only [Op.instr, exec, hk, ite_eq_left (show 0 ≤ k by omega), hkn]
    refine H.put (x := .vec s.heap.length) (hblt ho.1) ?_ (by exact H.running) (by rfl) ?_ ?_ ?_
    · rw [show s.heap.length = h.length by simp [H.heap]]; exact .ofVec h3
    · simp [H.heap, digits_zero]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact H.rows x hx
      · simp only [List.mem_singleton] at hx; subst hx
        refine ⟨Nat.pow_pos (by decide), ?_⟩
        simp only [refs, zero] at *; omega
    · simp only [State.next]; omega
  | read d v i =>
    simp only [Op.fits, Bool.and_eq_true] at ho
    simp only [evalOp, evalConst, evalCopy, evalInc, evalDec, evalMake, evalRead, evalWrite, evalLength, evalToNumber, evalToVector,
      force_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, div_op] at e
    obtain ⟨h1, e⟩ := cond_else_none e
    obtain ⟨h2, e⟩ := cond_else_none e
    have h1 := ble_true h1; have h2 := ble_true h2
    split at e
    · rename_i l b hrow
      obtain ⟨h3, e⟩ := cond_else_none e
      have h3 : digit base R i - zero < l := ble_true h3
      obtain ⟨hc, hb, hl⟩ := H.cells (hblt ho.2.1) h1 hrow
      obtain ⟨k, hk, hf⟩ := (H.regs i (hblt ho.2.2)).num (by simp only [refs, zero] at *; omega)
      have hkn : k.toNat = digit base R i - zero := by omega
      refine ⟨_, _, ?_, e⟩
      have hd : digit 2 b (digit base R i - zero) < 2 := digit_lt (by decide) _ _
      simp only [Op.instr, exec, hc, hk, ite_eq_left (show 0 ≤ k by omega), hkn, digits_getElem?,
        ite_eq_left h3]
      refine H.put (x := .num _) (hblt ho.1) ?_ (by exact H.running) (by rfl) (by exact H.heap) H.rows (by rfl)
      simp only [Holds, decide_eq_true_eq]
      split <;> simp only [refs, zero] at * <;> omega
    · exact absurd e (by simp)
  | write v i b =>
    simp only [Op.fits, Bool.and_eq_true] at ho
    simp only [evalOp, evalConst, evalCopy, evalInc, evalDec, evalMake, evalRead, evalWrite, evalLength, evalToNumber, evalToVector,
      force_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, div_op] at e
    obtain ⟨h1, e⟩ := cond_else_none e
    obtain ⟨h2, e⟩ := cond_else_none e
    obtain ⟨h4, e⟩ := cond_else_none e
    have h1 := ble_true h1; have h2 := ble_true h2
    have h4 := Nat.eq_of_beq_eq_true h4
    split at e
    · rename_i l bs hrow
      obtain ⟨h3, e⟩ := cond_else_none e
      have h3 : digit base R i - zero < l := ble_true h3
      obtain ⟨hc, hb, hl⟩ := H.cells (hblt ho.1) h1 hrow
      obtain ⟨k, hk, hf⟩ := (H.regs i (hblt ho.2.1)).num (by simp only [refs, zero] at *; omega)
      obtain ⟨x, hx, hx01, hv, hx1⟩ := bit_of_half h4 (H.regs b (hblt ho.2.2))
      have hkn : k.toNat = digit base R i - zero := by omega
      refine ⟨_, _, ?_, e⟩
      simp only [Op.instr, exec, hc, hk, hx, hkn, Problems.length_digits]
      rw [ite_eq_left ⟨(by omega : (0 : Int) ≤ k), h3, hx01⟩]
      refine H.pay 1 (by exact H.running) (by rfl) ?_ ?_ (by rfl)
      · simp only [H.heap, List.map_set, digits_change _ _ _ _ hv, hx1]
      · intro y hy
        rcases List.mem_or_eq_of_mem_set hy with hy | hy
        · exact H.rows y hy
        · subst hy; exact ⟨change_lt hv h3 hb, hl⟩
    · exact absurd e (by simp)
  | len d v =>
    simp only [Op.fits, Bool.and_eq_true] at ho
    simp only [evalOp, evalConst, evalCopy, evalInc, evalDec, evalMake, evalRead, evalWrite, evalLength, evalToNumber, evalToVector,
      force_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, div_op] at e
    obtain ⟨h1, e⟩ := cond_else_none e
    have h1 := ble_true h1
    split at e
    · rename_i l b hrow
      obtain ⟨hc, hb, hl⟩ := H.cells (hblt ho.2) h1 hrow
      refine ⟨_, _, ?_, e⟩
      simp only [Op.instr, exec, hc, Problems.length_digits]
      refine H.put (x := .num _) (hblt ho.1) ?_ (by exact H.running) (by rfl) (by exact H.heap) H.rows (by rfl)
      simp only [Holds, refs, zero] at *; omega
    · exact absurd e (by simp)
  | toNum d v =>
    simp only [Op.fits, Bool.and_eq_true] at ho
    simp only [evalOp, evalConst, evalCopy, evalInc, evalDec, evalMake, evalRead, evalWrite, evalLength, evalToNumber, evalToVector,
      force_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, div_op] at e
    obtain ⟨h1, e⟩ := cond_else_none e
    have h1 := ble_true h1
    split at e
    · rename_i l b hrow
      obtain ⟨h3, e⟩ := cond_none e
      have h3 := ble_false h3
      obtain ⟨hc, hb, hl⟩ := H.cells (hblt ho.2) h1 hrow
      refine ⟨_, _, ?_, e⟩
      simp only [Op.instr, exec, hc, Problems.length_digits, ofBits_digits hb]
      refine H.put (x := .num _) (hblt ho.1) ?_ (by exact H.running) (by rfl) (by exact H.heap) H.rows ?_
      · simp only [Holds, refs, zero] at *; omega
      · simp only [State.next]; omega
    · exact absurd e (by simp)
  | toBits d r =>
    simp only [Op.fits, Bool.and_eq_true] at ho
    simp only [evalOp, evalConst, evalCopy, evalInc, evalDec, evalMake, evalRead, evalWrite, evalLength, evalToNumber, evalToVector,
      force_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, div_op] at e
    obtain ⟨h1, e⟩ := cond_none e
    obtain ⟨h2, e⟩ := cond_else_none e
    obtain ⟨h3, e⟩ := cond_none e
    have h1 := ble_false h1; have h2 := ble_true h2; have h3 := ble_false h3
    obtain ⟨k, hk, hf⟩ := (H.regs r (hblt ho.2)).num h1
    have hkn : k.toNat = digit base R r - zero := by omega
    change next (h ++ [(bitLength (digit base R r - zero), _)])
      (put n R d _ (2 * bitLength (digit base R r - zero) + 1)) = _ at e
    refine ⟨_, _, ?_, e⟩
    simp only [Op.instr, exec, hk, ite_eq_left (show 0 ≤ k by omega), hkn, toBits_eq,
      Problems.length_digits]
    refine H.put (x := .vec s.heap.length) (hblt ho.1) ?_ (by exact H.running) (by rfl) ?_ ?_ ?_
    · rw [show s.heap.length = h.length by simp [H.heap]]; exact .ofVec h3
    · simp [H.heap]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact H.rows x hx
      · simp only [List.mem_singleton] at hx; subst hx
        have hm : digit base R r - zero < zero := by simp only [refs, zero] at *; omega
        generalize digit base R r - zero = m at *
        exact ⟨lt_bitLength m, bitLength_lt hm⟩
    · simp only [State.next]; omega

/-! ### Statements -/

theorem Rep.jump {n : Nat} {h : Rows} {R : Nat} {s : State} (H : Rep n h R s) :
    Rep n h (Run.pay n R 1) (tick s 1) :=
  H.pay 1 (s' := tick s 1) H.running rfl H.heap H.rows rfl

/-- If a comparison goes on to a result, both registers hold numbers, and it went
on with `yes` exactly if they are equal. -/
theorem compare_sound {n : Nat} {h : Rows} {R : Nat} {s : State} (H : Rep n h R s) {x y : Reg}
    (hx : x < n) (hy : y < n) {yes no : Rest} {a : Nat} (e : compare x y yes no h R = some a) :
    ∃ i j : Int, s.regs x = .num i ∧ s.regs y = .num j ∧
      ((i = j ∧ yes h R = some a) ∨ (i ≠ j ∧ no h R = some a)) := by
  obtain ⟨h1, e⟩ := cond_none e
  have h1 : digit base R x ||| digit base R y < refs := ble_false h1
  obtain ⟨i, hi, hfi⟩ := (H.regs x hx).num (Nat.lt_of_le_of_lt Nat.left_le_or h1)
  obtain ⟨j, hj, hfj⟩ := (H.regs y hy).num (Nat.lt_of_le_of_lt Nat.right_le_or h1)
  refine ⟨i, j, hi, hj, ?_⟩
  cases hb : Nat.beq (digit base R x) (digit base R y) with
  | true =>
    rw [hb] at e
    have := Nat.eq_of_beq_eq_true hb
    exact .inl ⟨by omega, e⟩
  | false =>
    rw [hb] at e
    have := Nat.ne_of_beq_eq_false hb
    exact .inr ⟨by omega, e⟩

/-- If `eval` goes on to a result after `c`, then the machine's language runs `c`
from the state that stands for the data, and the result is what `next` gives where
`c` ends, or what `again` gives where it calls itself. -/
theorem eval_sound (n rounds : Nat) (c : Stmt) (hc : Stmt.fits n c = true) :
    ∀ {again next : Rest} {h : Rows} {R : Nat} {s : State} {a : Nat}, Rep n h R s →
      eval n rounds c again next h R = some a →
      ∃ h' R' t k, Rep n h' R' t ∧ BigK c s t k ∧ (if k then again else next) h' R' = some a := by
  have hblt : ∀ {a b : Nat}, Nat.blt a b = true → a < b := fun h => ble_true h
  induction c with
  | skip => intro _ _ h R s a H e; exact ⟨h, R, s, false, H, .skip s, e⟩
  | again =>
    intro _ _ h R s a H e
    refine ⟨h, pay n R 1, tick s 1, true, H.jump, .again s H.running, ?_⟩
    have e : jump n _ h R = some a := e
    simp only [jump, force_eq] at e
    exact e
  | op o =>
    intro _ _ h R s a H e
    obtain ⟨h', R', H', e⟩ := evalOp_sound H hc e
    exact ⟨h', R', _, false, H', .op o s H'.running, e⟩
  | seq x y ihx ihy =>
    intro again next h R s a H e
    simp only [Stmt.fits, Bool.and_eq_true] at hc
    obtain ⟨h1, R1, u, k, H1, b1, e⟩ := ihx hc.1 H e
    cases k with
    | true => exact ⟨h1, R1, u, true, H1, .seq_again b1, e⟩
    | false =>
      obtain ⟨h2, R2, t, k, H2, b2, e⟩ := ihy hc.2 H1 e
      exact ⟨h2, R2, t, k, H2, .seq b1 b2, e⟩
  | ite cd x y ihx ihy =>
    intro again next h R s a H e
    simp only [Stmt.fits, Bool.and_eq_true] at hc
    -- the branch placed first in the code pays a jump past the other one at its end
    have near : ∀ {c : Stmt}, (∀ {again next : Rest} {h : Rows} {R : Nat} {s : State} {a : Nat},
        Rep n h R s → eval n rounds c again next h R = some a →
        ∃ h' R' t k, Rep n h' R' t ∧ BigK c s t k ∧
          (if k then again else next) h' R' = some a) →
        jump n (eval n rounds c again (jump n next)) h R = some a →
        ∃ h' R' t k, Rep n h' R' (past k t) ∧ BigK c (tick s 1) t k ∧
          (if k then again else next) h' R' = some a := by
      intro c ih e
      simp only [jump, force_eq] at e
      obtain ⟨h', R', t, k, H', b, e⟩ := ih H.jump e
      cases k with
      | true => exact ⟨h', R', t, true, H', b, e⟩
      | false =>
        refine ⟨h', pay n R' 1, t, false, H'.jump, b, ?_⟩
        have e : jump n next h' R' = some a := e
        simp only [jump, force_eq] at e
        exact e
    have far : ∀ {c : Stmt}, (∀ {again next : Rest} {h : Rows} {R : Nat} {s : State} {a : Nat},
        Rep n h R s → eval n rounds c again next h R = some a →
        ∃ h' R' t k, Rep n h' R' t ∧ BigK c s t k ∧
          (if k then again else next) h' R' = some a) →
        jump n (eval n rounds c again next) h R = some a →
        ∃ h' R' t k, Rep n h' R' t ∧ BigK c (tick s 1) t k ∧
          (if k then again else next) h' R' = some a := by
      intro c ih e
      simp only [jump, force_eq] at e
      exact ih H.jump e
    cases cd with
    | eq p q =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨i, j, hi, hj, ⟨hij, e⟩ | ⟨hij, e⟩⟩ :=
        compare_sound H (hblt hc.1.1) (hblt hc.1.2) e
      · obtain ⟨h', R', t, k, H', b, e⟩ := far (ihx hc.2.1) e
        exact ⟨h', R', t, k, H', .ite_eq_true hi hj hij b, e⟩
      · obtain ⟨h', R', t, k, H', b, e⟩ := near (ihy hc.2.2) e
        exact ⟨h', R', past k t, k, H', .ite_eq_false hi hj hij b, e⟩
    | ne p q =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨i, j, hi, hj, ⟨hij, e⟩ | ⟨hij, e⟩⟩ :=
        compare_sound H (hblt hc.1.1) (hblt hc.1.2) e
      · obtain ⟨h', R', t, k, H', b, e⟩ := far (ihy hc.2.2) e
        exact ⟨h', R', t, k, H', .ite_ne_false hi hj hij b, e⟩
      · obtain ⟨h', R', t, k, H', b, e⟩ := near (ihx hc.2.1) e
        exact ⟨h', R', past k t, k, H', .ite_ne_true hi hj hij b, e⟩
  | fix b ih =>
    intro again next h R s a H e
    -- `left` more calls of itself are allowed
    have go : ∀ (left : Nat) {h : Rows} {R : Nat} {s : State}, Rep n h R s →
        (Nat.rec (fun _ _ => none) (fun _ again => eval n rounds b again next) left : Rest) h R
          = some a →
        ∃ h' R' t, Rep n h' R' t ∧ Big (.fix b) s t ∧ next h' R' = some a := by
      intro left
      induction left with
      | zero => intro h R s _ e; exact absurd e (by simp)
      | succ left ihl =>
        intro h R s H e
        obtain ⟨h1, R1, u, k, H1, b1, e⟩ := ih hc H e
        cases k with
        | false => exact ⟨h1, R1, u, H1, .fix_done b1, e⟩
        | true =>
          obtain ⟨h2, R2, t, H2, b2, e⟩ := ihl H1 e
          exact ⟨h2, R2, t, H2, .fix_again b1 b2, e⟩
    obtain ⟨h', R', t, H', b', e⟩ := go rounds H e
    exact ⟨h', R', t, false, H', b', e⟩

/-! ### A whole run -/

/-- The number that holds `n` registers with the number 0 in each, and no steps. -/
def zeros : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add (zeros n) (Nat.mul zero (Nat.pow base n))

theorem zeros_lt (n : Nat) : zeros n < base ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change zeros n + zero * base ^ n < _
    have : 0 < base ^ n := Nat.pow_pos base_pos
    rw [Nat.pow_succ, Nat.mul_comm (base ^ n)]
    generalize base ^ n = q at *
    simp only [zero, base]; omega

theorem digit_zeros {n r : Nat} (h : r < n) : digit base (zeros n) r = zero := by
  induction n with
  | zero => omega
  | succ n ih =>
    change digit base (zeros n + zero * base ^ n) r = _
    by_cases e : r = n
    · subst e
      rw [digit_eq, div_add base_pos, Nat.div_eq_of_lt (zeros_lt r), Nat.zero_add]
      exact Nat.mod_eq_of_lt (by decide)
    · rw [digit_add base_pos (by omega)]; exact ih (by omega)

theorem zeros_rep (n : Nat) : Rep n [] (zeros n) (State.init zeroRegs []) where
  running := rfl
  regs r hr := by rw [digit_zeros hr]; exact ⟨by simp, by decide⟩
  heap := rfl
  rows := by simp
  steps := Nat.div_eq_of_lt (zeros_lt n)

/-- Start on input `d` with `n` registers, and go on with `next`. -/
def start (n : Nat) (d : Datum) (next : Rest) : Option Nat :=
  match d with
  | .num m => cond (Nat.ble zero m) none (force (change base (zeros n) 0 (Nat.add zero m)) (next []))
  | .row bits => cond (Nat.ble zero bits.length) none
      (force (ofBits bits) fun b => force (change base (zeros n) 0 refs) (next [(bits.length, b)]))

theorem ofBits_lt (bs : List Bool) : ofBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [ofBits, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega

theorem put_zero (n R r v : Nat) : put n R r v 0 = change base R r v := by
  change change base R r v + 0 * _ = _; simp

theorem start_sound {n : Nat} (hn : 0 < n) {d : Datum} {next : Rest} {a : Nat}
    (e : start n d next = some a) : ∃ h R, Rep n h R d.init ∧ next h R = some a := by
  cases d with
  | num m =>
    simp only [start, force_eq] at e
    obtain ⟨h1, e⟩ := cond_none e
    have h1 := ble_false h1
    refine ⟨_, _, ?_, e⟩
    rw [← put_zero]
    refine (zeros_rep n).put (x := .num m) hn ?_ rfl rfl rfl (by simp) rfl
    simp only [Holds, zero, refs, Nat.add_eq] at *; omega
  | row bits =>
    simp only [start, force_eq] at e
    obtain ⟨h1, e⟩ := cond_none e
    refine ⟨_, _, ?_, e⟩
    rw [← put_zero]
    refine (zeros_rep n).put (x := .vec 0) hn ⟨rfl, by decide⟩ rfl rfl ?_ ?_ rfl
    · simp [Datum.init, Problems.rowInit, State.init, digits_ofBits]
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨ofBits_lt bits, ble_false h1⟩

/-- At the end of the program: the steps, with one more to stop, if the answer is
`d`. -/
def finish (n : Nat) (d : Datum) : Rest := fun h R =>
  match d with
  | .num m => cond (Nat.ble zero m) none
      (cond (Nat.beq (digit base R 0) (Nat.add zero m)) (some (Nat.succ (Nat.div R (Nat.pow base n)))) none)
  | .row bits => cond (Nat.ble refs (digit base R 0))
      (match row h (Nat.sub (digit base R 0) refs) with
        | some (l, b) => cond (Nat.beq l bits.length) (cond (Nat.beq b (ofBits bits))
            (some (Nat.succ (Nat.div R (Nat.pow base n)))) none) none
        | none => none) none

theorem finish_sound {n : Nat} (hn : 0 < n) {d : Datum} {h : Rows} {R : Nat} {s : State}
    (H : Rep n h R s) {a : Nat} (e : finish n d h R = some a) : d.isAnswer s ∧ a = s.steps + 1 := by
  have hs : ∀ {a : Nat}, some (Nat.succ (Nat.div R (Nat.pow base n))) = some a → a = s.steps + 1 := by
    intro a e
    rw [← Option.some.inj e, ← H.steps]; rfl
  cases d with
  | num m =>
    simp only [finish] at e
    obtain ⟨h1, e⟩ := cond_none e
    obtain ⟨h2, e⟩ := cond_else_none e
    have h1 := ble_false h1
    have h2 : digit base R 0 = zero + m := Nat.eq_of_beq_eq_true h2
    obtain ⟨k, hk, hf⟩ := (H.regs 0 hn).num (by simp only [refs, zero] at *; omega)
    refine ⟨?_, hs e⟩
    have : k = m := by omega
    simp only [Datum.isAnswer, hk, this]
  | row bits =>
    simp only [finish] at e
    obtain ⟨h1, e⟩ := cond_else_none e
    have h1 := ble_true h1
    split at e
    · rename_i l b hrow
      obtain ⟨h2, e⟩ := cond_else_none e
      obtain ⟨h3, e⟩ := cond_else_none e
      have hs := hs e
      clear e
      have h2 := Nat.eq_of_beq_eq_true h2
      have h3 := Nat.eq_of_beq_eq_true h3
      subst h2 h3
      change row h (digit base R 0 - refs) = _ at hrow
      rw [row_eq] at hrow
      refine ⟨?_, hs⟩
      simp [Datum.isAnswer, Problems.answerRow, (H.regs 0 hn).vec h1, H.heap, hrow, digits_ofBits]
    · exact absurd e (by simp)

end Run

namespace Listing

open Run

/-- The steps `p` takes on input `i`, if it gives the right answer. -/
noncomputable def steps (l : Listing) (p : Scheme.Program) (rounds i : Nat) : Option Nat :=
  start p.vars.length (l.input i)
    (eval p.vars.length rounds p.main (fun _ _ => none) (finish p.vars.length (l.answer i)))

/-- `sum` plus the steps on the first `k` inputs, if every answer is right. -/
noncomputable def total (l : Listing) (p : Scheme.Program) (rounds k : Nat) : Nat → Option Nat :=
  Nat.rec some (fun i rest sum =>
    match l.steps p rounds i with
    | some t => force (Nat.add sum t) rest
    | none => none) k

/-- Whether `p` answers every input right, taking at most `num / den` steps on
average. A procedure may call itself up to `rounds` times in a row. -/
noncomputable def passes (l : Listing) (p : Scheme.Program) (rounds num den : Nat) : Bool :=
  cond (Nat.blt 0 p.vars.length) (cond (Stmt.fits p.vars.length p.main)
    (match l.total p rounds l.count 0 with
      | some sum => Nat.ble (Nat.mul sum den) (Nat.mul num l.count)
      | none => false) false) false

theorem steps_spec {l : Listing} {p : Scheme.Program} {rounds i t : Nat}
    (hn : 0 < p.vars.length) (hf : Stmt.fits p.vars.length p.main = true)
    (h : l.steps p rounds i = some t) :
    ∃ f, (run p.code f (l.input i).init).status = .halted ∧
      (run p.code f (l.input i).init).steps = t ∧
      (l.answer i).isAnswer (run p.code f (l.input i).init) := by
  obtain ⟨h0, R0, H0, e⟩ := start_sound hn h
  obtain ⟨h1, R1, s, k, H1, b, e⟩ := eval_sound _ _ _ hf H0 e
  cases k with
  | true => exact absurd e (by simp)
  | false =>
    obtain ⟨ha, hs⟩ := finish_sound hn H1 e
    obtain ⟨f, f1, f2, f3, f4, -⟩ := Scheme.Program.run b (by cases l.input i <;> rfl) H0.running
    refine ⟨f, f1, by rw [f2, hs], ?_⟩
    cases hd : l.answer i with
    | num m => rw [hd] at ha; simpa only [Datum.isAnswer, f3] using ha
    | row bits =>
      rw [hd] at ha; simpa only [Datum.isAnswer, Problems.answerRow, f3, f4] using ha

theorem total_spec {l : Listing} {p : Scheme.Program} {rounds : Nat} {k sum a : Nat}
    (h : l.total p rounds k sum = some a) :
    (∀ i, i < k → ∃ t, l.steps p rounds i = some t) ∧
      sum + ((List.range k).map fun i => (l.steps p rounds i).getD 0).sum = a := by
  induction k generalizing sum with
  | zero => exact ⟨by omega, by simpa using Option.some.inj (show some sum = some a from h)⟩
  | succ k ih =>
    have h : (match l.steps p rounds k with
      | some t => force (Nat.add sum t) (l.total p rounds k)
      | none => none) = some a := h
    split at h
    · rename_i t ht
      rw [force_eq] at h
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨fun i hi => ?_, ?_⟩
      · by_cases e : i = k
        · exact ⟨t, e ▸ ht⟩
        · exact h1 i (by omega)
      · rw [← h2, List.range_succ]; simp [ht]; omega
    · exact absurd h (by simp)

/-- What `passes` shows: on every input the machine halts with the right answer,
after `cost i` steps on input `i`, and the average of `cost` is at most
`num / den`. -/
theorem passes_spec {l : Listing} {p : Scheme.Program} {rounds num den : Nat}
    (h : l.passes p rounds num den = true) :
    ∃ cost : Nat → Nat,
      (∀ i, i < l.count → ∃ f, (run p.code f (l.input i).init).status = .halted ∧
        (run p.code f (l.input i).init).steps = cost i ∧
        (l.answer i).isAnswer (run p.code f (l.input i).init)) ∧
      ((List.range l.count).map cost).sum * den ≤ num * l.count := by
  unfold passes at h
  cases hn : Nat.blt 0 p.vars.length with
  | false => rw [hn] at h; exact absurd h (by simp)
  | true =>
    cases hf : Stmt.fits p.vars.length p.main with
    | false => rw [hn, hf] at h; exact absurd h (by simp)
    | true =>
      rw [hn, hf] at h
      simp only [Bool.cond_true] at h
      split at h
      · rename_i sum hsum
        obtain ⟨h1, h2⟩ := total_spec hsum
        refine ⟨fun i => (l.steps p rounds i).getD 0, fun i hi => ?_, ?_⟩
        · obtain ⟨t, ht⟩ := h1 i hi
          show ∃ f, _ ∧ _ = (l.steps p rounds i).getD 0 ∧ _
          rw [ht]; exact steps_spec (ble_true hn) hf ht
        · rw [Nat.zero_add] at h2; rw [h2]; exact ble_true h
      · exact absurd h (by simp)

/-- Whether `p` keeps every rule for a problem with this size cap whose inputs `l`
lists, and takes at most `num / den` steps on average. -/
noncomputable def accepts (l : Listing) (cap : Nat) (p : Scheme.Program) (rounds num den : Nat) :
    Bool :=
  p.valid && (Nat.ble p.code.byteSize cap && (Nat.blt 0 den && l.passes p rounds num den))

theorem accepts_spec {l : Listing} {cap : Nat} {p : Scheme.Program} {rounds num den : Nat}
    (h : l.accepts cap p rounds num den = true) :
    p.valid = true ∧ p.code.byteSize ≤ cap ∧ 0 < den ∧ l.passes p rounds num den = true := by
  simp only [accepts, Bool.and_eq_true] at h
  exact ⟨h.1, Run.ble_true h.2.1, Run.ble_true h.2.2.1, h.2.2.2⟩

end Listing

end BetterBound
