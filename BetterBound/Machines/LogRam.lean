import BetterBound.Machines.Halts
import BetterBound.Machines.Memory
import BetterBound.Machines.Valid
/-!
# The random access machine that pays for each digit

The RAM of S. A. Cook and R. A. Reckhow, "Time bounded random access machines", Journal of Computer
and System Sciences 7 (1973), with their logarithmic cost: an instruction costs as much as the
numbers it handles have digits. The input is in the first cells at the start, and the output is what
the memory holds at the end, so there are no instructions for reading and printing.

`copies` says that for each program of this machine there is a program of our language that does the
same in at most a constant times as many steps.
-/
namespace BetterBound.Machines

/-- The number of binary digits, and 1 for 0. -/
def len (z : Int) : Nat := 1 + z.natAbs.log2

namespace LogRam

/-- The instructions. `X i` is cell `i` of the memory. -/
inductive Instr where
  /-- `X i := c` -/
  | const (i : Nat) (c : Int)
  /-- `X i := X j + X k` -/
  | add (i j k : Nat)
  /-- `X i := X j - X k` -/
  | sub (i j k : Nat)
  /-- `X i := X (X j)` -/
  | load (i j : Nat)
  /-- `X (X i) := X j` -/
  | store (i j : Nat)
  /-- go to line `m` if `X j > 0` -/
  | jump (m j : Nat)

/-- The line that comes next, and the memory. -/
structure Config where
  line : Nat
  mem : Nat → Int

/-- One instruction, and its cost. The machine stops when there is no such line, or at an address
below 0. -/
def step (R : List Instr) (c : Config) : Option (Config × Nat) :=
  let X := c.mem
  match R[c.line]? with
  | none => none
  | some (.const i z) => some (⟨c.line + 1, write X i z⟩, 1)
  | some (.add i j k) => some (⟨c.line + 1, write X i (X j + X k)⟩, len (X j) + len (X k))
  | some (.sub i j k) => some (⟨c.line + 1, write X i (X j - X k)⟩, len (X j) + len (X k))
  | some (.load i j) =>
    if X j < 0 then none
    else some (⟨c.line + 1, write X i (X (X j).toNat)⟩, len (X j) + len (X (X j).toNat))
  | some (.store i j) =>
    if X i < 0 then none
    else some (⟨c.line + 1, write X (X i).toNat (X j)⟩, len (X i) + len (X j))
  | some (.jump m j) => some (⟨if 0 < X j then m else c.line + 1, X⟩, len (X j))

/-- The start: the numbers `x` are in the first cells, and all others hold 0. -/
def start (x : List Int) : Config := ⟨0, fun i => x.getD i 0⟩

/-- `R` stops on the input `x` at the cost `t`, and the memory is `m` then. -/
def Stops (R : List Instr) (x : List Int) (t : Nat) (m : Nat → Int) : Prop :=
  ∃ l, Halts (step R) (start x) t ⟨l, m⟩

/-! ## The program that copies a machine

Variable 0 is the line, and variable 1 the memory. -/

/-- The number in cell `j`. -/
def cell (j : Nat) : Expr := .call 19 [.var 1, digitsExpr (toBits j)]
/-- The digits of a whole number. -/
def digitsOf (e : Expr) : Expr := .op .vectorRef [e, .int 1]
/-- Whether a number is below 0. -/
def negative (e : Expr) : Expr := .op .vectorRef [e, .int 0]
/-- The memory after writing `e` to the address with the digits `a`. -/
def written (a e : Expr) : Expr := .call 21 [.var 1, a, e, .bool false]

/-- One line of the program of the machine, which has `n` lines. -/
def code (n l : Nat) : Instr → Expr
  | .const i z => goto (l + 1) (written (digitsExpr (toBits i)) (wholeExpr z))
  | .add i j k => goto (l + 1) (written (digitsExpr (toBits i)) (.call 12 [cell j, cell k]))
  | .sub i j k => goto (l + 1) (written (digitsExpr (toBits i)) (.call 13 [cell j, cell k]))
  | .load i j => .ite (negative (cell j)) (.var 1)
      (goto (l + 1) (written (digitsExpr (toBits i)) (.call 19 [.var 1, digitsOf (cell j)])))
  | .store i j => .ite (negative (cell i)) (.var 1)
      (goto (l + 1) (written (digitsOf (cell i)) (cell j)))
  | .jump m j => .ite (.ite (negative (cell j)) (.bool false) (digitsOf (cell j)))
      (goto m (.var 1)) (goto (l + 1) (.var 1))
where
  /-- Go on with line `l`, or with line `n` if there is no line `l`, and with the memory `m`. -/
  goto (l : Nat) (m : Expr) : Expr := .call 23 [.int (min l n : Nat), m]

/-- `(define (run line mem) ...)`: one instruction, then the next ones. -/
def run (R : List Instr) : Proc where
  name := "run"
  params := ["line", "mem"]
  body := switch (.var 0) R.length fun l => match R[l]? with
    | some i => code R.length l i
    | none => .var 1

/-- Put a list of numbers into the cells `i`, `i + 1`, and so on. -/
def fill : Program := procedures!
  "digit rest differ? same? smaller? drop-zeros turn-round more? plus minus signed add-signed
   add subtract equal less value zero-side one-side find climb put" "
(define (fill numbers i mem)
  (if numbers
      (fill (vector-ref numbers 1)
            (add i (vector #f (vector #t #f)))
            (put mem (vector-ref i 1) (vector-ref numbers 0) #f))
      mem))"

/-- `(define (start numbers) (run 0 (fill numbers 0 #f)))` -/
def main : Proc where
  name := "start"
  params := ["numbers"]
  body := .call 23 [.int 0, .call 22 [.var 0, .op .vector [.bool false, .bool false], .bool false]]

/-- `(define (start mem) (run 0 mem))`, for a memory that is there already. -/
def main' : Proc where
  name := "start"
  params := ["mem"]
  body := .call 23 [.int 0, .var 0]

/-- The program that copies `R`, with `z` as its last procedure: `main` or `main'`. -/
def program (R : List Instr) (z : Proc) : Program := (tools ++ fill) ++ [run R, z]

/-! ## Why it is right -/

theorem len_pos (z : Int) : 1 ≤ len z := by unfold len; omega
theorem length_le_len (z : Int) : (toBits z.natAbs).length ≤ len z := by
  have := length_toBits_le z.natAbs; unfold len; omega
theorem lt_len (z : Int) : z.natAbs < 2 ^ len z := by
  have := Nat.lt_log2_self (n := z.natAbs); unfold len; rwa [Nat.add_comm]

theorem longest_le_len {x y z : Int} (h : z.natAbs ≤ x.natAbs + y.natAbs) :
    longest x y z ≤ len x + len y := by
  have hx := lt_len x
  have hy := lt_len y
  have h1 : 2 ^ len x ≤ 2 ^ (len x + len y) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ len y ≤ 2 ^ (len x + len y) := Nat.pow_le_pow_right (by omega) (by omega)
  refine longest_le ?_ ?_ ?_ <;> rw [Nat.pow_succ] <;> omega

/-- What the constants in an instruction add to the cost of copying it. -/
def weight : Instr → Nat
  | .const i z => 1000 * ((toBits i).length + (toBits z.natAbs).length + 1)
  | .add i j k | .sub i j k => 1000 * ((toBits i).length + (toBits j).length + (toBits k).length + 1)
  | .load i j | .store i j => 1000 * ((toBits i).length + (toBits j).length + 1)
  | .jump _ j => 1000 * ((toBits j).length + 1)

/-- What copying one instruction costs at most, for each unit of its own cost. -/
def cost (R : List Instr) : Nat := R.length * (1 + R.length + 3) + (R.map weight).sum + 10

theorem weight_le {R : List Instr} {i : Instr} (h : i ∈ R) : weight i ≤ (R.map weight).sum := by
  induction R with
  | nil => cases h
  | cons j R ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

section
variable {R : List Instr} {z : Proc} {t : Tree} {m : Nat → Int} {H : Heap} {l : Nat} {vs : List Val}
  {e : Expr} {k : Nat}

theorem does_tool {f : Nat} {ds : List Data} {d : Data} {c : Nat} (h : Does tools f ds d c) :
    Does (program R z) f ds d c := (h.append _).append _

theorem makes_cell (h : t.Is m) (hs : ShowsAll H vs [.int l, t.data]) (j : Nat) :
    Makes (program R z) vs H (cell j) (.whole (m j)) (44 * (toBits j).length + 22) := by
  apply Makes.le
  · exact makes_call (makes_cons (makes_arg hs rfl) (makes_cons (makes_digits _) makes_nil))
      (h j ▸ does_tool (does_find (toBits j) t))
  · omega

theorem makes_written (hs : ShowsAll H vs [.int l, t.data]) {a : List Bool} {y : Int} {a' : Expr}
    {k' : Nat} (ha : Makes (program R z) vs H a' (.digits a) k)
    (he : Makes (program R z) vs H e (.whole y) k') :
    Makes (program R z) vs H (written a' e) (t.set y a).data (k + k' + 120 * a.length + 82) := by
  apply Makes.le
  · exact makes_call (makes_cons (makes_arg hs rfl) (makes_cons ha (makes_cons he
      (makes_cons makes_bool makes_nil)))) (does_tool (does_put t a y))
  · omega

theorem makes_digitsOf {x : Int} (h : Makes (program R z) vs H e (.whole x) k) :
    Makes (program R z) vs H (digitsOf e) (.digits (toBits x.natAbs)) (k + 2) := makes_ref h rfl
theorem makes_negative {x : Int} (h : Makes (program R z) vs H e (.whole x) k) :
    Makes (program R z) vs H (negative e) (.bool (x < 0)) (k + 2) := makes_ref h rfl

theorem digits_isTrue {n : Nat} : (Data.digits (toBits n)).isTrue = decide (0 < n) := by
  rw [Digits.toBits_eq]
  split <;> simp [Data.digits, Data.list, Data.isTrue] <;> omega

/-- Whether a number is above 0. -/
theorem makes_positive {x : Int} (h : Makes (program R z) vs H e (.whole x) k) :
    ∃ d, Makes (program R z) vs H (.ite (negative e) (.bool false) (digitsOf e)) d (2 * k + 6) ∧
      d.isTrue = decide (0 < x) := by
  by_cases hz : x < 0
  · refine ⟨.bool false, (makes_then (makes_negative h) (by simp [Data.isTrue, hz]) makes_bool).le
      (by omega), ?_⟩
    simp [Data.isTrue]; omega
  · refine ⟨_, (makes_else (makes_negative h) (by simp [Data.isTrue, hz]) (makes_digitsOf h)).le
      (by omega), ?_⟩
    rw [digits_isTrue, decide_eq_decide]; omega
end

/-- One step of the program does one step of the machine. -/
theorem round {R : List Instr} {z : Proc} {c : Config} {t : Tree} (h : t.Is c.mem) {H : Heap} {vs : List Val}
    {T : Nat} (hs : ShowsAll H vs [.int (min c.line R.length : Nat), t.data]) {Q : Val → State → Prop}
    (h0 : step R c = none → ∀ v H' T', Shows H' v t.data → T' ≤ T + cost R → Q v ⟨H', T'⟩)
    (h1 : ∀ c' k, step R c = some (c', k) → ∀ (t' : Tree) vs' H' T', t'.Is c'.mem →
      ShowsAll H' vs' [.int (min c'.line R.length : Nat), t'.data] → T' ≤ T + cost R * k →
      Calls (program R z) 23 vs' ⟨H', T'⟩ Q) :
    Calls (program R z) 23 vs ⟨H, T⟩ Q := by
  refine Calls.intro (g := run R) rfl hs.length ?_
  refine wp_switch (j := min c.line R.length) _ _ (makes_arg hs rfl) (Nat.min_le_right _ _)
    (List.prefix_refl _) fun u hu hc => ?_
  simp only at hu hc
  have stop : step R c = none → ∀ u : State, H <+: u.heap → u.steps + 1 ≤ T + cost R →
      WP (program R z) vs (.var 1) u Q := by
    intro hn u hu hc
    exact (makes_arg hs rfl u hu).mono fun v s ⟨_, h3, h4⟩ =>
      h0 hn v s.heap s.steps h3 (by simp only [Expr.use] at h4; omega)
  have go : ∀ {c' : Config} {k : Nat} {t' : Tree} {e : Expr} {k' : Nat} (u : State),
      step R c = some (c', k) → t'.Is c'.mem → Makes (program R z) vs H e t'.data k' →
      H <+: u.heap → u.steps + k' ≤ T + cost R * k →
      WP (program R z) vs (code.goto R.length c'.line e) u Q := by
    intro c' k t' e k' u hn ht he hu hc
    exact wp_last (makes_cons makes_int (makes_cons he makes_nil)) hu fun vs' H' T' h3 h4 =>
      h1 c' k hn t' vs' H' T' ht h3 (by omega)
  cases hi : R[c.line]? with
  | none =>
    have hl : R.length ≤ c.line := List.getElem?_eq_none_iff.mp hi
    rw [Nat.min_eq_right hl, List.getElem?_eq_none_iff.mpr (Nat.le_refl _)]
    exact stop (by simp [step, hi]) u hu (by simp only [cost]; omega)
  | some i =>
    have hl : c.line < R.length := (List.getElem?_eq_some_iff.mp hi).1
    rw [Nat.min_eq_left (by omega), hi]
    rw [Nat.min_eq_left (by omega)] at hs
    have hw := weight_le (List.mem_of_getElem? hi)
    -- the steps that are left for an instruction of cost `k` with constants of `A` digits
    have room : ∀ {A : Nat} (k : Nat), 1 ≤ k → weight i = 1000 * (A + 1) →
        u.steps + (1000 * A + 1000 * k + 10) ≤ T + cost R * k := by
      intro A k hk hA
      rw [hA] at hw
      have e1 := Nat.mul_le_mul_right k hw
      have e2 := Nat.mul_le_mul_left (R.length * (1 + R.length + 3) + 10) hk
      have e3 := Nat.mul_le_mul_left (1000 * A) hk
      rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.one_mul] at e1
      simp only [cost, Nat.add_mul] at e2 ⊢; omega
    have hcell (j : Nat) := makes_cell (R := R) (z := z) h hs j
    have hlen (j : Nat) := length_le_len (c.mem j)
    have hpos (j : Nat) := len_pos (c.mem j)
    cases i with
    | const i a =>
      refine go (c' := ⟨_, _⟩) u (by simp only [step, hi]; rfl) (h.write i a)
        (makes_written hs (makes_digits _) (makes_whole a)) hu ?_
      have := room 1 (Nat.le_refl _) rfl
      omega
    | add i j k =>
      have h3 := longest_le_len (Int.natAbs_add_le (c.mem j) (c.mem k))
      refine go (c' := ⟨_, _⟩) u (by simp only [step, hi]; rfl) (h.write i _)
        (makes_written hs (makes_digits _) (makes_call (makes_cons (hcell j) (makes_cons (hcell k) makes_nil))
          (does_tool ((does_add _ _).append _)))) hu ?_
      have := room (len (c.mem j) + len (c.mem k)) (by have := hpos j; omega) rfl
      have := hpos j
      omega
    | sub i j k =>
      have h3 := longest_le_len (Int.natAbs_sub_le (c.mem j) (c.mem k))
      refine go (c' := ⟨_, _⟩) u (by simp only [step, hi]; rfl) (h.write i _)
        (makes_written hs (makes_digits _) (makes_call (makes_cons (hcell j) (makes_cons (hcell k) makes_nil))
          (does_tool ((does_subtract _ _).append _)))) hu ?_
      have := room (len (c.mem j) + len (c.mem k)) (by have := hpos j; omega) rfl
      have := hpos j
      omega
    | load i j =>
      refine wp_test (makes_negative (hcell j)) hu (fun hb v hv hc' => ?_) fun hb v hv hc' => ?_
      · have hb : c.mem j < 0 := by simpa [Data.isTrue] using hb
        have := room 1 (Nat.le_refl _) rfl
        exact stop (by simp only [step, hi, hb, ite_true]) v (hu.trans hv) (by omega)
      · have hb : ¬ c.mem j < 0 := by simpa [Data.isTrue] using hb
        have e : (c.mem j).natAbs = (c.mem j).toNat := by omega
        have hf := does_tool (R := R) (z := z) (does_find (toBits (c.mem j).natAbs) t)
        rw [e, h] at hf
        refine go (c' := ⟨_, _⟩) v (by simp only [step, hi, hb, ite_false]; rfl) (h.write i _)
          (makes_written hs (makes_digits _) (makes_call (makes_cons (makes_arg hs rfl)
            (makes_cons (e ▸ makes_digitsOf (hcell j)) makes_nil)) hf)) (hu.trans hv) ?_
        have := room (len (c.mem j) + len (c.mem (c.mem j).toNat)) (by have := hpos j; omega) rfl
        have h4 := hlen j
        have := hpos j
        rw [e] at h4
        omega
    | store i j =>
      refine wp_test (makes_negative (hcell i)) hu (fun hb v hv hc' => ?_) fun hb v hv hc' => ?_
      · have hb : c.mem i < 0 := by simpa [Data.isTrue] using hb
        have := room 1 (Nat.le_refl _) rfl
        exact stop (by simp only [step, hi, hb, ite_true]) v (hu.trans hv) (by omega)
      · have hb : ¬ c.mem i < 0 := by simpa [Data.isTrue] using hb
        have e : (c.mem i).natAbs = (c.mem i).toNat := by omega
        refine go (c' := ⟨_, _⟩) v (by simp only [step, hi, hb, ite_false]; rfl)
          (h.write (c.mem i).toNat _)
          (makes_written hs (e ▸ makes_digitsOf (hcell i)) (hcell j)) (hu.trans hv) ?_
        have := room (len (c.mem i) + len (c.mem j)) (by have := hpos i; omega) rfl
        have h4 := hlen i
        have := hpos i
        rw [e] at h4
        omega
    | jump m j =>
      obtain ⟨d, h3, h4⟩ := makes_positive (hcell j)
      have := room (len (c.mem j)) (hpos j) rfl
      have := hpos j
      refine wp_test h3 hu (fun hb v hv hc' => ?_) fun hb v hv hc' => ?_ <;>
        simp only [h4, decide_eq_true_eq, decide_eq_false_iff_not] at hb
      · exact go (c' := ⟨m, c.mem⟩) (k := len (c.mem j)) v (by simp only [step, hi, hb, ite_true]) h (makes_arg hs rfl)
          (hu.trans hv) (by omega)
      · exact go (c' := ⟨c.line + 1, c.mem⟩) (k := len (c.mem j)) v
          (by simp only [step, hi, hb, ite_false]) h (makes_arg hs rfl)
          (hu.trans hv) (by omega)

theorem run_spec {R : List Instr} {z : Proc} {c d : Config} {n : Nat} (h : Halts (step R) c n d) :
    ∀ {t : Tree} {H : Heap} {vs : List Val} {T : Nat}, t.Is c.mem →
      ShowsAll H vs [.int (min c.line R.length : Nat), t.data] →
      Calls (program R z) 23 vs ⟨H, T⟩ fun v s => ∃ t' : Tree, t'.Is d.mem ∧
        Shows s.heap v t'.data ∧ s.steps ≤ T + cost R * (n + 1) := by
  induction h with
  | stop h =>
    intro t H vs T ht hs
    refine round ht hs (fun _ v H' t' h1 h2 => ⟨t, ht, h1, by simp only; omega⟩) fun c' k h1 => ?_
    rw [h] at h1; cases h1
  | step h _ ih =>
    intro t H vs T ht hs
    refine round ht hs (fun h1 => ?_) fun c' k h1 t' vs' H' T' h2 h3 h4 => ?_
    · rw [h] at h1; cases h1
    · rw [h] at h1; cases h1
      refine (ih h2 h3).mono fun v s ⟨t', h5, h6, h7⟩ => ⟨t', h5, h6, ?_⟩
      rw [Nat.add_assoc, Nat.mul_add]
      omega

/-! ## Filling the memory at the start -/

/-- The tree `t` after writing `x` to the cells from `i` on. -/
def filled (t : Tree) (i : Nat) : List Int → Tree
  | [] => t
  | a :: x => filled (t.set a (toBits i)) (i + 1) x

theorem filled_get (x : List Int) : ∀ (t : Tree) (i j : Nat), (filled t i x).get (toBits j) =
    if j < i then t.get (toBits j) else x.getD (j - i) (t.get (toBits j)) := by
  induction x with
  | nil => intro t i j; simp [filled]
  | cons a x ih =>
    intro t i j
    rw [filled, ih]
    simp only [Tree.get_set, toBits_inj]
    by_cases h1 : j < i
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega)]
    · by_cases h2 : j = i
      · subst h2; simp
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right (by omega),
          show j - i = (j - (i + 1)) + 1 by omega, List.getD_cons_succ]

theorem does_fill (N : Nat) (x : List Int) : ∀ (t : Tree) (i : Nat), i + x.length ≤ N →
    Does (tools ++ fill) 22 [.list (x.map .whole), .whole i, t.data] (filled t i x).data
      (x.length * (300 * N.log2 + 700) + 10) := by
  induction x with
  | nil => intro t i _; does; simp
  | cons a x ih =>
    intro t i hi
    rw [List.length_cons] at hi
    have h1 := ih (t.set a (toBits i)) (i + 1) (by omega)
    have h2 := ((does_add i 1).append treeProcedures).append fill
    have h3 := (does_put t (toBits i) a).append fill
    have h4 : longest i 1 (i + 1) ≤ N.log2 := longest_log (by omega) (by omega) (by omega)
    have h5 := Nat.le_trans (length_toBits_le i) (Nat.succ_le_succ (log2_mono (show i ≤ N by omega)))
    does [h1, h2, h3]
    have h6 : (a :: x).length * (300 * N.log2 + 700) =
      x.length * (300 * N.log2 + 700) + (300 * N.log2 + 700) := by rw [List.length_cons, Nat.succ_mul]
    rw [h6]
    simp only [List.length_cons, List.length_nil]
    omega

section
variable {R : List Instr} {z : Proc} {e a : Expr}

theorem fine_cell (j : Nat) : Fine (program R z) [] 23 ["line", "mem"] (cell j) :=
  fine_call (forall_mem_two (fine_var (by simp)) (fine_digits _)) (q := tools[19]) rfl rfl (by simp)
theorem fine_part {i : Nat} (h : Fine (program R z) [] 23 ["line", "mem"] e) :
    Fine (program R z) [] 23 ["line", "mem"] (.op .vectorRef [e, .int i]) :=
  fine_op (forall_mem_two h fine_int) rfl (by simp)
theorem fine_written (ha : Fine (program R z) [] 23 ["line", "mem"] a)
    (h : Fine (program R z) [] 23 ["line", "mem"] e) :
    Fine (program R z) [] 23 ["line", "mem"] (written a e) :=
  fine_call (List.forall_mem_cons.mpr ⟨fine_var (by simp), List.forall_mem_cons.mpr
    ⟨ha, forall_mem_two h fine_bool⟩⟩) (q := tools[21]) rfl rfl (by simp)
theorem last_goto (n l : Nat) (h : Fine (program R z) [] 23 ["line", "mem"] e) :
    Last (program R z) 23 ["line", "mem"] (code.goto n l e) :=
  last_call (forall_mem_two fine_int h) (q := run R) rfl rfl (Nat.le_refl _)

theorem last_code (n l : Nat) (i : Instr) :
    Last (program R z) 23 ["line", "mem"] (code n l i) := by
  have hm : Fine (program R z) [] 23 ["line", "mem"] (.var 1) := fine_var (by simp)
  cases i with
  | const i a => exact last_goto _ _ (fine_written (fine_digits _) (fine_whole a))
  | add i j k =>
    exact last_goto _ _ (fine_written (fine_digits _)
      (fine_call (forall_mem_two (fine_cell j) (fine_cell k)) (q := tools[12]) rfl rfl (by simp)))
  | sub i j k =>
    exact last_goto _ _ (fine_written (fine_digits _)
      (fine_call (forall_mem_two (fine_cell j) (fine_cell k)) (q := tools[13]) rfl rfl (by simp)))
  | load i j =>
    exact last_ite (fine_part (fine_cell j)) (last_var (by simp)) (last_goto _ _ (fine_written
      (fine_digits _) (fine_call (forall_mem_two hm (fine_part (fine_cell j))) (q := tools[19])
        rfl rfl (by simp))))
  | store i j =>
    exact last_ite (fine_part (fine_cell i)) (last_var (by simp)) (last_goto _ _ (fine_written
      (fine_part (fine_cell i)) (fine_cell j)))
  | jump m j =>
    exact last_ite (fine_ite (fine_part (fine_cell j)) fine_bool (fine_part (fine_cell j)))
      (last_goto _ _ hm) (last_goto _ _ hm)
end

/-- The program keeps to the rules of the language. -/
theorem valid (R : List Instr) {z : Proc} (h : z = main ∨ z = main') : (program R z).valid = true := by
  refine valid_append _ _ [⟨"run", ["line", "mem"], .int 0⟩, z] rfl (by simp)
    (by rcases h with rfl | rfl <;> decide +kernel) (by rcases h with rfl | rfl <;> decide +kernel)
    fun i f hf => ?_
  match i with
  | 0 =>
    obtain rfl : run R = f := by simpa using hf
    refine last_switch (fine_var (by simp [run])) fun j => ?_
    split
    · exact last_code _ _ _
    · exact last_var (by simp [run])
  | 1 =>
    obtain rfl : z = f := by simpa using hf
    rcases h with rfl | rfl
    case inr =>
      exact last_call (forall_mem_two fine_int (fine_var (Nat.zero_lt_succ _))) (q := run R) rfl rfl
        (by decide)
    have h1 : Fine (program R main) [] 24 ["numbers"] (.call 22 [.var 0, .op .vector [.bool false, .bool false],
        .bool false]) :=
      fine_call (List.forall_mem_cons.mpr ⟨fine_var (by simp), forall_mem_two
        (fine_vector (forall_mem_two fine_bool fine_bool)) fine_bool⟩) (q := fill[0]) rfl rfl (by simp)
    exact last_call (forall_mem_two fine_int h1) (q := run R) rfl rfl (by decide)
  | i + 2 => simp at hf

/-- **The RAM that pays for each digit can be copied at the same speed.** For each program `R` of
this machine there is a program of our language, and a number `C` that depends only on `R`, with this
property: if `R` stops on the numbers `x` at the cost `t`, then the program, given `x` as a linked
list, answers with everything `R` has in its memory at the end, in at most `C * (t + 1)` steps, and
`C * n * log n` more to put the `n` numbers of the input into the memory. -/
theorem copies (R : List Instr) : ∃ (p : Program) (C : Nat), p.valid = true ∧
    ∀ x t m, Stops R x t m →
      p.Answers [.list (x.map .whole)] fun d n => (∃ tree : Tree, d = tree.data ∧ tree.Is m) ∧
        n ≤ C * (t + x.length * len x.length + 1) := by
  refine ⟨program R main, 1000 + cost R, valid R (.inl rfl), fun x t m ⟨l, h⟩ => ?_⟩
  obtain ⟨-, hs⟩ := putAll_spec [.list (x.map .whole)] []
  simp only [Program.Answers]
  generalize putAll [Data.list (x.map .whole)] [] = r at hs ⊢
  obtain ⟨vs, H⟩ := r
  refine Calls.intro (g := main) rfl hs.length ?_
  have hf := (does_fill x.length x .leaf 0 (by omega)).append [run R, main]
  have h1 : Makes (program R main) vs H (.op .vector [.bool false, .bool false]) (.whole 0) 4 := by
    apply Makes.le
    · makes
    · decide
  have h2 : Makes (program R main) vs H (.bool false) Tree.leaf.data 0 := makes_bool
  refine wp_last (makes_cons makes_int (makes_cons (makes_call (makes_cons (makes_arg hs rfl)
    (makes_cons h1 (makes_cons h2 makes_nil))) hf) makes_nil)) (List.prefix_refl _) ?_
  intro vs' H' T' h3 h4
  have h5 : (filled .leaf 0 x).Is (start x).mem := fun i => by
    rw [filled_get, Tree.get_leaf]; simp [start]
  refine (run_spec h (c := start x) h5 (by simpa [start] using h3)).mono
    fun v s ⟨t', h6, h7, h8⟩ => ⟨_, h7, ⟨t', rfl, h6⟩, ?_⟩
  have h9 : x.length * (300 * x.length.log2 + 700) ≤ 700 * (x.length * len x.length) := by
    rw [Nat.mul_left_comm]
    refine Nat.mul_le_mul_left _ ?_
    simp only [len, Int.natAbs_natCast]; omega
  have h10 := Nat.mul_le_mul_left 1000 (show x.length * len x.length + 1 ≤ t + x.length * len x.length + 1 by omega)
  have h11 := Nat.mul_le_mul_left (cost R) (show t + 1 ≤ t + x.length * len x.length + 1 by omega)
  rw [Nat.add_mul]
  simp only at h4
  omega

/-- The same when the memory is there from the start, as a tree: nothing is added to `C * (t + 1)`. -/
theorem copies_memory (R : List Instr) : ∃ (p : Program) (C : Nat), p.valid = true ∧
    ∀ (tree : Tree) (m : Nat → Int) t c, tree.Is m → Halts (step R) ⟨0, m⟩ t c →
      p.Answers [tree.data] fun d n => (∃ tree' : Tree, d = tree'.data ∧ tree'.Is c.mem) ∧
        n ≤ C * (t + 1) := by
  refine ⟨program R main', 1 + cost R, valid R (.inr rfl), fun tree m t c ht h => ?_⟩
  obtain ⟨-, hs⟩ := putAll_spec [tree.data] []
  simp only [Program.Answers]
  generalize putAll [tree.data] [] = r at hs ⊢
  obtain ⟨vs, H⟩ := r
  refine Calls.intro (g := main') rfl hs.length ?_
  refine wp_last (makes_cons makes_int (makes_cons (makes_arg hs rfl) makes_nil))
    (List.prefix_refl _) fun vs' H' T' h3 h4 => ?_
  refine (run_spec h ht (by simpa using h3)).mono
    fun v s ⟨t', h6, h7, h8⟩ => ⟨_, h7, ⟨t', rfl, h6⟩, ?_⟩
  rw [Nat.add_mul]
  simp only at h4
  omega

end LogRam
end BetterBound.Machines
