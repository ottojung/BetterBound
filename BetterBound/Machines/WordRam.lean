import BetterBound.Machines.Halts
import BetterBound.Machines.Valid
import BetterBound.Machines.WordTools
/-!
# The word RAM

The machine that running times of algorithms usually refer to (M. L. Fredman and D. E. Willard,
"Surpassing the information theoretic bound with fusion trees", Journal of Computer and System
Sciences 47 (1993); T. Hagerup, "Sorting and searching on the word RAM", STACS 1998). Every register
and every cell of the memory holds a word of `w` binary digits, and every instruction costs 1. The
instructions are the usual ones: addition, subtraction, digit by digit "and", "or" and "exclusive
or", shifts by any distance, and multiplication. The same program works for every `w`.

`copies` says that for each program without multiplication there is a program of our language that ends
with the same memory, whenever the machine stops, and takes at most a constant times `w` steps for each instruction. With multiplication it is `w * w`.
-/
namespace BetterBound.Machines.WordRam

/-- What can be done with two words. -/
inductive Calc where
  | add | sub | mul | and | or | xor
  /-- shift towards the higher digits -/
  | up
  /-- shift towards the lower digits -/
  | down

/-- The result, of which only the lowest `w` digits are kept. -/
def Calc.value (w : Nat) (o : Calc) (a b : Nat) : Nat :=
  match o with
  | .add => (a + b) % 2 ^ w
  | .sub => (a + 2 ^ w - b) % 2 ^ w
  | .mul => a * b % 2 ^ w
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .up => (a <<< b) % 2 ^ w
  | .down => a >>> b

/-- The instructions. `r i` is register `i`, and `m a` is the cell of the memory at the address `a`. -/
inductive Instr where
  /-- `r i := c` -/
  | const (i c : Nat)
  /-- `r i := r j (o) r k` -/
  | compute (o : Calc) (i j k : Nat)
  /-- `r i := m (r j)` -/
  | load (i j : Nat)
  /-- `m (r i) := r j` -/
  | store (i j : Nat)
  /-- go to line `l` if `r i < r j` -/
  | jump (l i j : Nat)

structure Config where
  line : Nat
  reg : Nat → Nat
  mem : Nat → Nat

/-- One instruction, which costs 1. The machine stops when there is no such line. -/
def step (w : Nat) (R : List Instr) (c : Config) : Option (Config × Nat) :=
  let r := c.reg
  match R[c.line]? with
  | none => none
  | some (.const i a) => some (⟨c.line + 1, write r i (a % 2 ^ w), c.mem⟩, 1)
  | some (.compute o i j k) => some (⟨c.line + 1, write r i (o.value w (r j) (r k)), c.mem⟩, 1)
  | some (.load i j) => some (⟨c.line + 1, write r i (c.mem (r j)), c.mem⟩, 1)
  | some (.store i j) => some (⟨c.line + 1, r, write c.mem (r i) (r j)⟩, 1)
  | some (.jump l i j) => some (⟨if r i < r j then l else c.line + 1, r, c.mem⟩, 1)

/-- The start: the words `x` are in the first cells of the memory. All other cells and all registers
hold 0. -/
def start (x : List Nat) : Config := ⟨0, fun _ => 0, fun i => x.getD i 0⟩

/-- With words of `w` digits, `R` stops on the input `x` after `t` instructions, and the memory is
`m` then. -/
def Stops (w : Nat) (R : List Instr) (x : List Nat) (t : Nat) (m : Nat → Nat) : Prop :=
  ∃ l r, Halts (step w R) (start x) t ⟨l, r, m⟩

/-- Whether the program multiplies. -/
def Instr.multiplies : Instr → Bool
  | .compute .mul _ _ _ => true
  | _ => false

/-! ## The program that copies a machine

Variable 0 is the line, 1 the registers, 2 the memory, and 3 the word length as a list of marks. -/

def register (j : Nat) : Expr := .call 19 [.var 1, digitsExpr (toBits j)]
def digitsOf (e : Expr) : Expr := .op .vectorRef [e, .int 1]
def writeRegister (i : Nat) (e : Expr) : Expr := .call 21 [.var 1, digitsExpr (toBits i), e, .bool false]

def calcExpr (o : Calc) (a b : Expr) : Expr :=
  match o with
  | .add => .call 25 [.call 12 [a, b], .var 3]
  | .sub => .call 25 [.call 13 [.call 12 [a, .op .vector [.bool false,
      .call 28 [.var 3, .op .vector [.bool true, .bool false]]]], b], .var 3]
  | .mul => .call 35 [a, b, .var 3]
  | .and => .call 27 [a, b, .bool true, .bool false]
  | .or => .call 27 [a, b, .bool true, .bool true]
  | .xor => .call 27 [a, b, .bool false, .bool true]
  | .up => .call 33 [.bool true, a, b, .var 3]
  | .down => .call 33 [.bool false, a, b, .var 3]

/-- One line of the program of the machine, which has `n` lines. -/
def code (n l : Nat) : Instr → Expr
  | .const i a => goto (l + 1) (writeRegister i (.call 25 [wholeExpr a, .var 3])) (.var 2)
  | .compute o i j k => goto (l + 1) (writeRegister i (calcExpr o (register j) (register k))) (.var 2)
  | .load i j =>
    goto (l + 1) (writeRegister i (.call 19 [.var 2, digitsOf (register j)])) (.var 2)
  | .store i j =>
    goto (l + 1) (.var 1) (.call 21 [.var 2, digitsOf (register i), register j, .bool false])
  | .jump m i j => .ite (.call 15 [register i, register j])
      (goto m (.var 1) (.var 2)) (goto (l + 1) (.var 1) (.var 2))
where
  goto (l : Nat) (r m : Expr) : Expr := .call 36 [.int (min l n : Nat), r, m, .var 3]

def names : List String := ["line", "registers", "mem", "w"]

/-- `(define (run line registers mem w) ...)`: one instruction, then the next ones. -/
def run (R : List Instr) : Proc where
  name := "run"
  params := names
  body := switch (.var 0) R.length fun l => match R[l]? with
    | some i => code R.length l i
    | none => .var 2

/-- `(define (start numbers w) (run 0 #f (fill numbers 0 #f) w))` -/
def main : Proc where
  name := "start"
  params := ["numbers", "w"]
  body := .call 36 [.int 0, .bool false,
    .call 22 [.var 0, .op .vector [.bool false, .bool false], .bool false], .var 1]

/-- The program that copies `R`, for all word lengths. -/
def program (R : List Instr) : Program := wordTools ++ [run R, main]

/-! ## Why it is right -/

/-- What one instruction may take: `w * w` for a multiplication, and `w` for the others. -/
def price (w : Nat) (i : Instr) : Nat := if i.multiplies then w * w else w

theorem value_lt {w : Nat} (o : Calc) {a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    o.value w a b < 2 ^ w := by
  cases o <;> simp only [Calc.value] <;> first
    | exact Nat.mod_lt _ (Nat.two_pow_pos w)
    | exact Nat.and_lt_two_pow _ hb
    | exact Nat.or_lt_two_pow ha hb
    | exact Nat.xor_lt_two_pow ha hb
    | exact Nat.lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) ha

section
variable {R : List Instr} {H : Heap} {vs : List Val} {l w : Nat} {r m : Tree}
  {f : Nat → Nat} {e a b : Expr} {k x y : Nat}

/-- What the variables hold. -/
abbrev vars (l : Nat) (r m : Tree) (w : Nat) : List Data := [.int l, r.data, m.data, .marks w]

theorem makes_register (h : r.Is fun i => (f i : Int)) (hs : ShowsAll H vs (vars l r m w)) (j : Nat) :
    Makes (program R) vs H (register j) (.nat (f j)) (44 * (toBits j).length + 22) := by
  have h1 := ((does_find (toBits j) r).append fill |>.append wordProcedures).append [run R, main]
  rw [h j] at h1
  apply Makes.le
  · exact makes_call (makes_cons (makes_arg hs rfl) (makes_cons (makes_digits _) makes_nil)) h1
  · omega

theorem makes_writeRegister (hs : ShowsAll H vs (vars l r m w)) (i : Nat)
    (h : Makes (program R) vs H e (.nat x) k) :
    Makes (program R) vs H (writeRegister i e) (r.set x (toBits i)).data
      (k + 124 * (toBits i).length + 82) := by
  have h1 := ((does_put r (toBits i) x).append fill |>.append wordProcedures).append [run R, main]
  apply Makes.le
  · exact makes_call (makes_cons (makes_arg hs rfl) (makes_cons (makes_digits _) (makes_cons h
      (makes_cons makes_bool makes_nil)))) h1
  · omega

theorem makes_digitsOf (h : Makes (program R) vs H e (.nat x) k) :
    Makes (program R) vs H (digitsOf e) (.digits (toBits x)) (k + 2) := makes_ref (nat_eq x ▸ h) rfl

theorem makes_calc (hs : ShowsAll H vs (vars l r m w)) (hw : 1 ≤ w) (o : Calc) (i j k : Nat) {c : Nat}
    (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (ha : Makes (program R) vs H a (.nat x) c) (hb : Makes (program R) vs H b (.nat y) c) :
    Makes (program R) vs H (calcExpr o a b) (.nat (o.value w x y))
      (2 * c + 3000 * price w (.compute o i j k)) := by
  have hv : Makes (program R) vs H (.var 3) (.marks w) 1 := makes_arg hs rfl
  have h2 : 2 ^ (w + 2) = 4 * 2 ^ w := by rw [Nat.pow_add, Nat.mul_comm]
  have low (n : Nat) := (does_low (toBits n) w).append [run R, main]
  simp only [ofBits_toBits, ← nat_eq] at low
  cases o with
  | add =>
    have h1 := (does_add_nat (w := w) (x := x) (y := y) (by omega)).append [run R, main]
    exact (makes_call (makes_cons (makes_call (makes_cons ha (makes_cons hb makes_nil)) h1)
      (makes_cons hv makes_nil)) (low _)).le (by simp only [price, Instr.multiplies]; simp; omega)
  | sub =>
    have h1 := (does_pad w [true]).append [run R, main]
    have h3 : Data.vec [.bool false, .digits (List.replicate w false ++ [true])] = .nat (2 ^ w) := by
      rw [nat_eq]
      have := toBits_ofBits (List.replicate w false)
      rw [ofBits_append, ofBits_replicate, List.length_replicate, ofBits, ofBits, Nat.zero_add,
        show 2 ^ w * (true.toNat + 2 * 0) = 2 ^ w by simp] at this
      rw [this]
    have h4 := (does_add_nat (w := w) (x := x) (y := 2 ^ w) (by omega)).append [run R, main]
    have h5 := (does_subtract_nat (w := w) (x := x + 2 ^ w) (y := y) (by omega) (by omega)).append
      [run R, main]
    rw [← h3] at h4
    exact (makes_call (makes_cons (makes_call (makes_cons (makes_call (makes_cons ha (makes_cons
      (makes_vector (makes_cons makes_bool (makes_cons (makes_call (makes_cons hv (makes_cons
        (makes_vector (makes_cons makes_bool (makes_cons makes_bool makes_nil)) rfl) makes_nil)) h1)
          makes_nil)) rfl) makes_nil)) h4) (makes_cons hb makes_nil)) h5) (makes_cons hv makes_nil))
      (low _)).le (by
        simp only [price, Instr.multiplies, List.length_cons, List.length_nil]; simp; omega)
  | mul =>
    have h1 := (does_product x y w hx hy).append [run R, main]
    refine (makes_call (makes_cons ha (makes_cons hb (makes_cons hv makes_nil))) h1).le ?_
    have h3 : w ≤ w * w := Nat.le_mul_of_pos_left _ hw
    simp only [price, Instr.multiplies, ite_true, Nat.mul_add]
    rw [Nat.mul_left_comm w 500 w, Nat.mul_comm w 1500]
    omega
  | and =>
    have h1 := (does_combine true false x y (x &&& y) w hx hy (by simp)).append [run R, main]
    exact (makes_call (makes_cons ha (makes_cons hb (makes_cons makes_bool (makes_cons makes_bool
      makes_nil)))) h1).le (by simp only [price, Instr.multiplies]; simp; omega)
  | or =>
    have h1 := (does_combine true true x y (x ||| y) w hx hy (by simp)).append [run R, main]
    exact (makes_call (makes_cons ha (makes_cons hb (makes_cons makes_bool (makes_cons makes_bool
      makes_nil)))) h1).le (by simp only [price, Instr.multiplies]; simp; omega)
  | xor =>
    have h1 := (does_combine false true x y (x ^^^ y) w hx hy (by
      intro i; rw [Nat.testBit_xor]; cases x.testBit i <;> cases y.testBit i <;> rfl)).append [run R, main]
    exact (makes_call (makes_cons ha (makes_cons hb (makes_cons makes_bool (makes_cons makes_bool
      makes_nil)))) h1).le (by simp only [price, Instr.multiplies]; simp; omega)
  | up =>
    have h1 := (does_shifted true x y w hx).append [run R, main]
    exact (makes_call (makes_cons makes_bool (makes_cons ha (makes_cons hb (makes_cons hv makes_nil)))) h1).le
      (by simp only [price, Instr.multiplies]; simp; omega)
  | down =>
    have h1 := (does_shifted false x y w hx).append [run R, main]
    exact (makes_call (makes_cons makes_bool (makes_cons ha (makes_cons hb (makes_cons hv makes_nil)))) h1).le
      (by simp only [price, Instr.multiplies]; simp; omega)
end

/-- What the constants in an instruction add to the cost of copying it. -/
def weight : Instr → Nat
  | .const i a => 5000 * ((toBits i).length + (toBits a).length + 1)
  | .compute _ i j k => 5000 * ((toBits i).length + (toBits j).length + (toBits k).length + 1)
  | .load i j | .store i j | .jump _ i j => 5000 * ((toBits i).length + (toBits j).length + 1)

/-- What copying one instruction costs at most, for each unit of `price`. -/
def cost (R : List Instr) : Nat := R.length * (1 + R.length + 3) + (R.map weight).sum + 10

theorem weight_le {R : List Instr} {i : Instr} (h : i ∈ R) : weight i ≤ (R.map weight).sum := by
  induction R with
  | nil => cases h
  | cons j R ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- All registers and all cells hold words. -/
def Fits (w : Nat) (c : Config) : Prop := (∀ i, c.reg i < 2 ^ w) ∧ ∀ i, c.mem i < 2 ^ w

theorem Fits.write {w : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2 ^ w) (i : Nat) {y : Nat}
    (hy : y < 2 ^ w) : ∀ j, write f i y j < 2 ^ w := fun j => by
  unfold Machines.write; split
  · exact hy
  · exact h j

theorem write_cast (f : Nat → Nat) (i y : Nat) :
    (fun j => ((write f i y j : Nat) : Int)) = write (fun j => (f j : Int)) i (y : Int) := by
  funext j; unfold write; split <;> rfl

theorem length_word {w x : Nat} (h : x < 2 ^ w) : (toBits x).length ≤ w := by
  rw [length_toBits]; split
  · omega
  · next h0 => exact (Nat.log2_lt h0).mpr h

/-- The most that one instruction of `R` may take. -/
def most (w : Nat) (R : List Instr) : Nat := if R.any Instr.multiplies then w * w else w

theorem price_le {w : Nat} (hw : 1 ≤ w) {R : List Instr} {i : Instr} (h : i ∈ R) :
    price w i ≤ most w R := by
  unfold price most
  by_cases h1 : i.multiplies = true
  · rw [ite_eq_left h1, ite_eq_left (List.any_eq_true.mpr ⟨i, h, h1⟩)]; exact Nat.le_refl _
  · rw [ite_eq_right h1]; split
    · exact Nat.le_mul_of_pos_left _ hw
    · exact Nat.le_refl _

theorem most_pos {w : Nat} (hw : 1 ≤ w) (R : List Instr) : 1 ≤ most w R := by
  unfold most; split
  · exact Nat.mul_pos hw hw
  · exact hw

theorem le_most {w : Nat} (hw : 1 ≤ w) (R : List Instr) : w ≤ most w R := by
  unfold most; split
  · exact Nat.le_mul_of_pos_left _ hw
  · exact Nat.le_refl _

/-- One step of the program does one step of the machine. -/
theorem round {R : List Instr} {w : Nat} (hw : 1 ≤ w) {c : Config} (hf : Fits w c) {r m : Tree}
    (hr : r.Is fun i => (c.reg i : Int)) (hm : m.Is fun i => (c.mem i : Int)) {H : Heap}
    {vs : List Val} {T : Nat} (hs : ShowsAll H vs (vars (min c.line R.length) r m w))
    {Q : Val → State → Prop}
    (h0 : step w R c = none → ∀ v H' T', Shows H' v m.data → T' ≤ T + cost R → Q v ⟨H', T'⟩)
    (h1 : ∀ c', step w R c = some (c', 1) → ∀ (r' m' : Tree) vs' H' T', Fits w c' →
      r'.Is (fun i => (c'.reg i : Int)) → m'.Is (fun i => (c'.mem i : Int)) →
      ShowsAll H' vs' (vars (min c'.line R.length) r' m' w) → T' ≤ T + cost R * most w R →
      Calls (program R) 36 vs' ⟨H', T'⟩ Q) :
    Calls (program R) 36 vs ⟨H, T⟩ Q := by
  refine Calls.intro (g := run R) rfl hs.length ?_
  refine wp_switch (j := min c.line R.length) _ _ (makes_arg hs rfl) (Nat.min_le_right _ _)
    (List.prefix_refl _) fun u hu hc => ?_
  simp only at hu hc
  have go : ∀ {c' : Config} {r' m' : Tree} {e e' : Expr} {k k' : Nat} (u : State),
      step w R c = some (c', 1) → Fits w c' → r'.Is (fun i => (c'.reg i : Int)) →
      m'.Is (fun i => (c'.mem i : Int)) → Makes (program R) vs H e r'.data k →
      Makes (program R) vs H e' m'.data k' → H <+: u.heap →
      u.steps + k + k' + 1 ≤ T + cost R * most w R →
      WP (program R) vs (code.goto R.length c'.line e e') u Q := by
    intro c' r' m' e e' k k' u hn h2 h3 h4 he he' hu hc
    exact wp_last (makes_cons makes_int (makes_cons he (makes_cons he' (makes_cons (makes_arg hs rfl)
      makes_nil)))) hu fun vs' H' T' h5 h6 => h1 c' hn r' m' vs' H' T' h2 h3 h4 h5 (by omega)
  cases hi : R[c.line]? with
  | none =>
    have hl : R.length ≤ c.line := List.getElem?_eq_none_iff.mp hi
    rw [Nat.min_eq_right hl, List.getElem?_eq_none_iff.mpr (Nat.le_refl _)]
    exact (makes_arg hs rfl u hu).mono fun v s ⟨_, h3, h4⟩ =>
      h0 (by simp [step, hi]) v s.heap s.steps h3
        (by simp only [Expr.use] at h4; simp only [cost]; omega)
  | some i =>
    have hl : c.line < R.length := (List.getElem?_eq_some_iff.mp hi).1
    rw [Nat.min_eq_left (by omega), hi]
    rw [Nat.min_eq_left (by omega)] at hs
    have hw' := weight_le (List.mem_of_getElem? hi)
    have hk := price_le hw (List.mem_of_getElem? hi)
    -- the steps that are left for an instruction with constants of `A` digits
    have room : ∀ {A : Nat}, weight i = 5000 * (A + 1) →
        u.steps + (5000 * A + 5000 * most w R + 10) ≤ T + cost R * most w R := by
      intro A hA
      rw [hA] at hw'
      have hk := most_pos hw R
      have e1 := Nat.mul_le_mul_right (most w R) hw'
      have e2 := Nat.mul_le_mul_left (R.length * (1 + R.length + 3) + 10) hk
      have e3 := Nat.mul_le_mul_left (5000 * A) hk
      rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.one_mul] at e1
      simp only [cost, Nat.add_mul] at e2 ⊢; omega
    have hreg (j : Nat) := makes_register (R := R) hr hs j
    have hlen (j : Nat) := length_word (hf.1 j)
    have hmost := le_most hw R
    have hmem (j : Nat) : Does (program R) 19 [m.data, .digits (toBits (c.reg j))]
        (.nat (c.mem (c.reg j))) (40 * (toBits (c.reg j)).length + 20) := by
      have h1 := ((does_find (toBits (c.reg j)) m).append fill |>.append wordProcedures).append
        [run R, main]
      rwa [hm] at h1
    cases i with
    | const i a =>
      have h2 := (does_low (toBits a) w).append [run R, main]
      rw [ofBits_toBits, ← nat_eq] at h2
      refine go (c' := ⟨_, _, _⟩) u (by simp only [step, hi]; rfl)
        ⟨Fits.write hf.1 i (Nat.mod_lt a (Nat.two_pow_pos w)), hf.2⟩
        (write_cast c.reg i _ ▸ hr.write i _) hm
        (makes_writeRegister hs i (makes_call (makes_cons (makes_whole (a : Int))
          (makes_cons (makes_arg hs rfl) makes_nil)) h2)) (makes_arg hs rfl) hu ?_
      have := room rfl
      rw [Int.natAbs_natCast]
      omega
    | compute o i j k =>
      refine go (c' := ⟨_, _, _⟩) u (by simp only [step, hi]; rfl)
        ⟨Fits.write hf.1 i (value_lt o (hf.1 j) (hf.1 k)), hf.2⟩
        (write_cast c.reg i _ ▸ hr.write i _) hm
        (makes_writeRegister hs i (makes_calc hs hw o i j k (hf.1 j) (hf.1 k)
          ((hreg j).le (Nat.le_max_left _ (44 * (toBits k).length + 22)))
          ((hreg k).le (Nat.le_max_right _ _)))) (makes_arg hs rfl) hu ?_
      have := room rfl
      omega
    | load i j =>
      refine go (c' := ⟨_, _, _⟩) u (by simp only [step, hi]; rfl)
        ⟨Fits.write hf.1 i (hf.2 _), hf.2⟩ (write_cast c.reg i _ ▸ hr.write i _) hm
        (makes_writeRegister hs i (makes_call (makes_cons (makes_arg hs rfl) (makes_cons
          (makes_digitsOf (hreg j)) makes_nil)) (hmem j))) (makes_arg hs rfl) hu ?_
      have := room rfl
      have := hlen j
      omega
    | store i j =>
      have h2 := ((does_put m (toBits (c.reg i)) (c.reg j)).append fill |>.append wordProcedures).append
        [run R, main]
      refine go (c' := ⟨_, _, _⟩) u (by simp only [step, hi]; rfl)
        ⟨hf.1, Fits.write hf.2 _ (hf.1 j)⟩ hr (write_cast c.mem (c.reg i) _ ▸ hm.write _ _)
        (makes_arg hs rfl) (makes_call (makes_cons (makes_arg hs rfl) (makes_cons
          (makes_digitsOf (hreg i)) (makes_cons (hreg j) (makes_cons makes_bool makes_nil)))) h2) hu ?_
      have := room rfl
      have := hlen i
      omega
    | jump n i j =>
      have h2 := (does_less_nat (y := c.reg j) (hf.1 i)).append [run R, main]
      have := room rfl
      refine wp_test (makes_call (makes_cons (hreg i) (makes_cons (hreg j) makes_nil)) h2) hu
        (fun hb v hv hc' => ?_) fun hb v hv hc' => ?_ <;>
        simp only [Data.isTrue, decide_eq_true_eq, decide_eq_false_iff_not] at hb
      · exact go (c' := ⟨n, c.reg, c.mem⟩) v (by simp only [step, hi, hb, ite_true]) hf hr hm
          (makes_arg hs rfl) (makes_arg hs rfl) (hu.trans hv) (by omega)
      · exact go (c' := ⟨c.line + 1, c.reg, c.mem⟩) v (by simp only [step, hi, hb, ite_false]) hf hr hm
          (makes_arg hs rfl) (makes_arg hs rfl) (hu.trans hv) (by omega)

theorem step_cost {w : Nat} {R : List Instr} {c c' : Config} {k : Nat}
    (h : step w R c = some (c', k)) : k = 1 := by
  unfold step at h; dsimp only at h; split at h <;> simp at h <;> exact h.2.symm

theorem run_spec {R : List Instr} {w : Nat} (hw : 1 ≤ w) {c d : Config} {n : Nat}
    (h : Halts (step w R) c n d) : ∀ {r m : Tree} {H : Heap} {vs : List Val} {T : Nat}, Fits w c →
      r.Is (fun i => (c.reg i : Int)) → m.Is (fun i => (c.mem i : Int)) →
      ShowsAll H vs (vars (min c.line R.length) r m w) →
      Calls (program R) 36 vs ⟨H, T⟩ fun v s => ∃ m' : Tree, m'.Is (fun i => (d.mem i : Int)) ∧
        Shows s.heap v m'.data ∧ s.steps ≤ T + cost R * most w R * (n + 1) := by
  induction h with
  | stop h =>
    intro r m H vs T hf hr hm hs
    refine round hw hf hr hm hs (fun _ v H' t' h1 h2 => ⟨m, hm, h1, ?_⟩) fun c' h1 => ?_
    · have := Nat.mul_le_mul_left (cost R) (most_pos hw R)
      simp only; omega
    · rw [h] at h1; cases h1
  | step h _ ih =>
    intro r m H vs T hf hr hm hs
    cases step_cost h
    refine round hw hf hr hm hs (fun h1 => ?_) fun c' h1 r' m' vs' H' T' h2 h3 h4 h5 h6 => ?_
    · rw [h] at h1; cases h1
    · rw [h] at h1; cases h1
      refine (ih h2 h3 h4 h5).mono fun v s ⟨t', h7, h8, h9⟩ => ⟨t', h7, h8, ?_⟩
      rw [Nat.add_assoc 1, Nat.mul_add]
      omega

/-! ## The rules of the language -/

section
variable {R : List Instr} {e a b : Expr}

/-- Something that may be an argument in `run`. -/
abbrev Arg (R : List Instr) (e : Expr) : Prop := Fine (program R) [] 36 names e

theorem arg_var {x : Nat} (h : x < 4) : Arg R (.var x) := fine_var h
theorem arg_register (j : Nat) : Arg R (register j) :=
  fine_call (forall_mem_two (arg_var (by decide)) (fine_digits _)) (q := tools[19]) rfl rfl (by decide)
theorem arg_digitsOf (h : Arg R e) : Arg R (digitsOf e) :=
  fine_op (forall_mem_two h fine_int) rfl (by simp)
theorem arg_writeRegister (i : Nat) (h : Arg R e) : Arg R (writeRegister i e) :=
  fine_call (forall_mem_four (arg_var (by decide)) (fine_digits _) h fine_bool) (q := tools[21])
    rfl rfl (by decide)
theorem arg_low (h : Arg R e) : Arg R (.call 25 [e, .var 3]) :=
  fine_call (forall_mem_two h (arg_var (by decide))) (q := wordProcedures[2]) rfl rfl (by decide)

theorem arg_calc (o : Calc) (ha : Arg R a) (hb : Arg R b) : Arg R (calcExpr o a b) := by
  have h3 : Arg R (.var 3) := arg_var (by decide)
  cases o with
  | add => exact arg_low (fine_call (forall_mem_two ha hb) (q := tools[12]) rfl rfl (by decide))
  | sub =>
    exact arg_low (fine_call (forall_mem_two (fine_call (forall_mem_two ha (fine_vector (forall_mem_two
      fine_bool (fine_call (forall_mem_two h3 (fine_vector (forall_mem_two fine_bool fine_bool)))
        (q := wordProcedures[5]) rfl rfl (by decide))))) (q := tools[12]) rfl rfl (by decide)) hb)
          (q := tools[13]) rfl rfl (by decide))
  | mul => exact fine_call (forall_mem_three ha hb h3) (q := wordProcedures[12]) rfl rfl (by decide)
  | and | or | xor =>
    exact fine_call (forall_mem_four ha hb fine_bool fine_bool) (q := wordProcedures[4]) rfl rfl (by decide)
  | up | down =>
    exact fine_call (forall_mem_four fine_bool ha hb h3) (q := wordProcedures[10]) rfl rfl (by decide)

theorem last_goto (n l : Nat) (ha : Arg R a) (hb : Arg R b) :
    Last (program R) 36 names (code.goto n l a b) :=
  last_call (forall_mem_four fine_int ha hb (arg_var (by decide))) (q := run R) rfl rfl (Nat.le_refl _)

theorem last_code (n l : Nat) (i : Instr) : Last (program R) 36 names (code n l i) := by
  have h1 : Arg R (.var 1) := arg_var (by decide)
  have h2 : Arg R (.var 2) := arg_var (by decide)
  cases i with
  | const i a => exact last_goto _ _ (arg_writeRegister i (arg_low (fine_whole _))) h2
  | compute o i j k =>
    exact last_goto _ _ (arg_writeRegister i (arg_calc o (arg_register j) (arg_register k))) h2
  | load i j =>
    exact last_goto _ _ (arg_writeRegister i (fine_call (forall_mem_two h2
      (arg_digitsOf (arg_register j))) (q := tools[19]) rfl rfl (by decide))) h2
  | store i j =>
    exact last_goto _ _ h1 (fine_call (forall_mem_four h2 (arg_digitsOf (arg_register i))
      (arg_register j) fine_bool) (q := tools[21]) rfl rfl (by decide))
  | jump m i j =>
    exact last_ite (fine_call (forall_mem_two (arg_register i) (arg_register j)) (q := tools[15])
      rfl rfl (by decide)) (last_goto _ _ h1 h2) (last_goto _ _ h1 h2)
end

/-- The program keeps to the rules of the language. -/
theorem valid (R : List Instr) : (program R).valid = true := by
  refine valid_append _ _ [⟨"run", names, .int 0⟩, main] rfl (by simp) (by decide +kernel)
    (by decide +kernel) fun i f hf => ?_
  match i with
  | 0 =>
    obtain rfl : run R = f := by simpa using hf
    refine last_switch (arg_var (by decide)) fun j => ?_
    split
    · exact last_code _ _ _
    · exact last_var (show 2 < names.length by decide)
  | 1 =>
    obtain rfl : main = f := by simpa using hf
    have h1 : Fine (program R) [] 37 ["numbers", "w"]
        (.call 22 [.var 0, .op .vector [.bool false, .bool false], .bool false]) :=
      fine_call (forall_mem_three (fine_var (by decide)) (fine_vector (forall_mem_two fine_bool fine_bool))
        fine_bool) (q := fill[0]) rfl rfl (by decide)
    exact last_call (forall_mem_four fine_int fine_bool h1 (fine_var (by decide))) (q := run R) rfl rfl
      (by decide)
  | i + 2 => simp at hf

/-! ## The result -/

/-- **The word RAM can be copied at the price of one step for each digit of a word.** For each
program `R` of the word RAM there is one program of our language for all word lengths, and a number
`C` that depends only on `R`, with this property. Let `R` stop on the words `x` after `t`
instructions, with words of `w` digits. Then the program, given `x` as a linked list and `w` as a
list of marks, answers with everything `R` has in its memory at the end, in at most
`C * w * (t + n + 1)` steps, where `n` is the number of words in `x`. If `R` multiplies, `w * w`
takes the place of `w`.

Each word of `x` is given by the linked list of its digits, not as a number of the language, and so are
the words in the answer, which is a tree with the cells of the memory. -/
theorem copies (R : List Instr) : ∃ (p : Program) (C : Nat), p.valid = true ∧
    ∀ w x t m, 1 ≤ w → x.length ≤ 2 ^ w → (∀ a ∈ x, a < 2 ^ w) → Stops w R x t m →
      p.Answers [.list (x.map .nat), .marks w] fun d n =>
        (∃ tree : Tree, d = tree.data ∧ tree.Is fun i => (m i : Int)) ∧
        n ≤ C * (if R.any Instr.multiplies then w * w else w) * (t + x.length + 1) := by
  refine ⟨program R, 1100 + cost R, valid R, fun w x t m hw hx hxw ⟨l, r, h⟩ => ?_⟩
  obtain ⟨-, hs⟩ := putAll_spec [.list (x.map .nat), .marks w] []
  simp only [Program.Answers]
  generalize putAll [Data.list (x.map .nat), .marks w] [] = q at hs ⊢
  obtain ⟨vs, H⟩ := q
  refine Calls.intro (g := main) rfl hs.length ?_
  have hf := ((does_fill (2 ^ w) (x.map fun a : Nat => (a : Int)) .leaf 0 (by simpa using hx)).append
    wordProcedures).append [run R, main]
  rw [List.map_map, List.length_map, Nat.log2_two_pow] at hf
  have h1 : Makes (program R) vs H (.op .vector [.bool false, .bool false]) (.whole 0) 4 := by
    apply Makes.le
    · makes
    · decide
  have h2 : Makes (program R) vs H (.bool false) Tree.leaf.data 0 := makes_bool
  refine wp_last (makes_cons makes_int (makes_cons h2 (makes_cons (makes_call (makes_cons
    (makes_arg hs rfl) (makes_cons h1 (makes_cons h2 makes_nil))) hf) (makes_cons (makes_arg hs rfl)
      makes_nil)))) (List.prefix_refl _) ?_
  intro vs' H' T' h3 h4
  have h5 : (filled .leaf 0 (x.map fun a : Nat => (a : Int))).Is fun i => ((start x).mem i : Int) :=
    fun i => by
      rw [filled_get, Tree.get_leaf]
      simp only [start, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases x[i]? <;> simp [*]
  have h6 : Tree.leaf.Is fun i => ((start x).reg i : Int) := fun i => by
    rw [Tree.get_leaf]; rfl
  have h7 : Fits w (start x) := ⟨fun i => Nat.two_pow_pos w, fun i => by
    simp only [start, List.getD_eq_getElem?_getD]
    cases h8 : x[i]? with
    | none => exact Nat.two_pow_pos w
    | some a => exact hxw a (List.mem_of_getElem? h8)⟩
  refine (run_spec hw h (c := start x) h7 h6 h5 (by
      rw [show min (start x).line R.length = 0 from Nat.zero_min _]; exact h3)).mono
    fun v s ⟨t', h8, h9, h10⟩ => ⟨_, h9, ⟨t', rfl, h8⟩, ?_⟩
  change _ ≤ (1100 + cost R) * most w R * _
  have e1 : x.length * (300 * w + 700) + 40 ≤ 1100 * most w R * (t + x.length + 1) := by
    have e2 := le_most hw R
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (show x.length + 1 ≤ t + x.length + 1 by omega))
    rw [Nat.mul_add (1100 * _), Nat.mul_one, Nat.mul_comm (1100 * _)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have e3 := Nat.mul_le_mul_left (cost R * most w R) (show t + 1 ≤ t + x.length + 1 by omega)
  rw [Nat.add_mul, Nat.add_mul]
  simp only at h4
  omega

end BetterBound.Machines.WordRam
