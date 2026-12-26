import BetterBound.Machines.Build
import BetterBound.Machines.Halts
import BetterBound.Prices.Digits
/-!
# Turing machines

A deterministic Turing machine with any number of tapes, as in textbooks (Hopcroft, Motwani and
Ullman, "Introduction to Automata Theory, Languages, and Computation", section 8.4.1; Arora and
Barak, "Computational Complexity", section 1.2). In one step it reads the symbols under its
heads, writes a symbol on each tape, moves each head by at most one cell, and changes its state.

`copies` says that for each such machine there is a program of our language that does the same
in at most a constant times as many steps.
-/
namespace BetterBound.Machines

/-- Where a head goes. -/
inductive Move | left | stay | right

/-- A Turing machine. Symbol 0 is the blank, and state 0 is the first one. -/
structure Turing where
  tapes : Nat
  /-- The symbols are 0, 1, ..., `symbols`. -/
  symbols : Nat
  /-- The states are 0, 1, ..., `states`. -/
  states : Nat
  /-- What to do in a state with these symbols under the heads: the next state, and for each tape
  the symbol to write and where the head goes. `none` means stop. -/
  next : Fin (states + 1) → (Fin tapes → Fin (symbols + 1)) →
    Option (Fin (states + 1) × (Fin tapes → Fin (symbols + 1) × Move))

/-- A tape, seen from its head. Both sides start next to the head, and all cells beyond the ones
listed are blank. -/
structure Tape (n : Nat) where
  left : List (Fin (n + 1))
  head : Fin (n + 1)
  right : List (Fin (n + 1))

/-- Write a symbol, then move the head. -/
def Tape.act {n : Nat} (t : Tape n) (a : Fin (n + 1)) : Move → Tape n
  | .left => ⟨t.left.tail, t.left.headD 0, a :: t.right⟩
  | .stay => ⟨t.left, a, t.right⟩
  | .right => ⟨a :: t.left, t.right.headD 0, t.right.tail⟩

namespace Turing
variable (M : Turing)

/-- What a machine is doing at some moment. -/
structure Config where
  state : Fin (M.states + 1)
  tape : Fin M.tapes → Tape M.symbols

/-- One step, which costs 1. -/
def step (c : M.Config) : Option (M.Config × Nat) :=
  (M.next c.state fun i => (c.tape i).head).map fun (q, w) =>
    (⟨q, fun i => (c.tape i).act (w i).1 (w i).2⟩, 1)

/-- The start: the word `x` is on the first tape, with the head on its first symbol. -/
def start (x : List (Fin (M.symbols + 1))) : M.Config where
  state := 0
  tape i := if i.val = 0 then ⟨[], x.headD 0, x.tail⟩ else ⟨[], 0, []⟩

/-- `M` stops on the word `x` after `t` steps, and looks like `c` then. -/
def Stops (x : List (Fin (M.symbols + 1))) (t : Nat) (c : M.Config) : Prop :=
  Halts M.step (M.start x) t c

end Turing

/-! ## The same things as values of our language -/

/-- A linked list: `(vector first rest)`, and `#f` for the empty list. -/
def _root_.BetterBound.Data.list : List Data → Data
  | [] => .bool false
  | d :: ds => .vec [d, Data.list ds]

/-- A linked list of symbols. -/
def _root_.BetterBound.Data.word {n : Nat} (x : List (Fin n)) : Data := Data.list (x.map fun a => .int a.val)

/-- A tape: `(vector left head right)`. -/
def Tape.data {n : Nat} (t : Tape n) : Data := .vec [.word t.left, .int t.head.val, .word t.right]

/-- A configuration: `(vector state (vector tape ...))`. -/
def Turing.Config.data {M : Turing} (c : M.Config) : Data :=
  .vec [.int c.state.val, .vec (List.ofFn fun i => (c.tape i).data)]

/-! ## The program that copies a machine -/
namespace Turing

/-- `(vector-ref e i)` -/
def ref (e : Expr) (i : Nat) : Expr := .op .vectorRef [e, .int i]
/-- The first symbol of a list, or a blank. -/
def first (e : Expr) : Expr := .ite e (ref e 0) (.int 0)
/-- The list without its first symbol. -/
def rest (e : Expr) : Expr := .ite e (ref e 1) (.bool false)

/-- The tape `t` after writing `a` and moving the head. -/
def act (t : Expr) (a : Nat) : Move → Expr
  | .left => .op .vector [rest (ref t 0), first (ref t 0), .op .vector [.int a, ref t 2]]
  | .stay => .op .vector [ref t 0, .int a, ref t 2]
  | .right => .op .vector [.op .vector [.int a, ref t 0], first (ref t 2), rest (ref t 2)]

variable (M : Turing)

/-- What to do once the state `q` and the symbols `a` under the heads are known. Variable 0 is the
state and variable 1 the vector of tapes. -/
def leaf (q : Fin (M.states + 1)) (a : Fin M.tapes → Fin (M.symbols + 1)) : Expr :=
  match M.next q a with
  | none => .op .vector [.var 0, .var 1]
  | some (q', w) => .call 0 [.int q'.val,
      .op .vector (List.ofFn fun i => act (ref (.var 1) i.val) (w i).1.val (w i).2)]

/-- A number as a symbol or a state. -/
def fin (n j : Nat) : Fin (n + 1) := Fin.ofNat (n + 1) j

/-- Look at the symbols under the last `k` heads, one after another. `a` holds the ones that are
already known. -/
def look (q : Fin (M.states + 1)) : Nat → (Fin M.tapes → Fin (M.symbols + 1)) → Expr
  | 0, a => M.leaf q a
  | k + 1, a => switch (ref (ref (.var 1) k) 1) M.symbols fun j =>
      look q k fun i => if i.val = k then fin M.symbols j else a i

/-- `(define (run q tapes) ...)`: one step, then the next ones. -/
def run : Proc where
  name := "run"
  params := ["q", "tapes"]
  body := switch (.var 0) M.states fun j => M.look (fin M.states j) M.tapes fun _ => 0

/-- `(define (start word) ...)`: put the word on the first tape. -/
def main : Proc where
  name := "start"
  params := ["word"]
  body := .call 0 [.int 0, .op .vector (List.ofFn fun i : Fin M.tapes =>
    if i.val = 0 then .op .vector [.bool false, first (.var 0), rest (.var 0)]
    else .op .vector [.bool false, .int 0, .bool false])]

/-- The program that copies the machine `M`. -/
def program : Program := [M.run, M.main]

/-! ## Why it is right -/

section
variable {p : Program} {env : List Val} {H : Heap} {e : Expr} {c n : Nat}

theorem makes_first {x : List (Fin (n + 1))} (h : Makes p env H e (.word x) c) :
    Makes p env H (first e) (.int (x.headD 0).val) (2 * c + 4) := by
  refine (makes_ite h (c' := c + 2) ?_ ?_).le (by omega) <;> intro hb
  · cases x with
    | nil => simp [Data.word, Data.list, Data.isTrue] at hb
    | cons a x => exact makes_ref h rfl
  · cases x with
    | nil => exact makes_int.le (by omega)
    | cons a x => simp [Data.word, Data.list, Data.isTrue] at hb

theorem makes_rest {x : List (Fin (n + 1))} (h : Makes p env H e (.word x) c) :
    Makes p env H (rest e) (.word x.tail) (2 * c + 4) := by
  refine (makes_ite h (c' := c + 2) ?_ ?_).le (by omega) <;> intro hb
  · cases x with
    | nil => simp [Data.word, Data.list, Data.isTrue] at hb
    | cons a x => exact makes_ref h rfl
  · cases x with
    | nil => exact makes_bool.le (by omega)
    | cons a x => simp [Data.word, Data.list, Data.isTrue] at hb

theorem makes_act {t : Tape n} (h : Makes p env H e t.data c) (a : Fin (n + 1)) (m : Move) :
    Makes p env H (act e a.val m) (t.act a m).data (5 * c + 40) := by
  have h0 : Makes p env H (ref e 0) (.word t.left) (c + 2) := makes_ref h rfl
  have h2 : Makes p env H (ref e 2) (.word t.right) (c + 2) := makes_ref h rfl
  cases m with
  | left =>
    exact (makes_vector (makes_cons (makes_rest h0) (makes_cons (makes_first h0) (makes_cons
      (makes_vector (makes_cons makes_int (makes_cons h2 makes_nil)) rfl) makes_nil))) rfl).le
      (by simp only [List.length_cons, List.length_nil]; omega)
  | stay =>
    exact (makes_vector (makes_cons h0 (makes_cons makes_int (makes_cons h2 makes_nil))) rfl).le
      (by simp only [List.length_cons, List.length_nil]; omega)
  | right =>
    exact (makes_vector (makes_cons (makes_vector (makes_cons makes_int (makes_cons h0 makes_nil)) rfl)
      (makes_cons (makes_first h2) (makes_cons (makes_rest h2) makes_nil))) rfl).le
      (by simp only [List.length_cons, List.length_nil]; omega)
end

/-- What copying one step takes at most, apart from looking at the state and the symbols. -/
def leafCost : Nat := 57 * M.tapes + 8

/-- What looking at the symbols takes at most. -/
def lookCost : Nat := M.tapes * (M.symbols * (3 + 2 + M.symbols + 3))

/-- What copying one step takes at most. -/
def cost : Nat := M.states * (1 + M.states + 3) + M.lookCost + M.leafCost

variable {M}

/-- What is known in the middle of a run: `ts` holds the tapes of `c`. -/
def Holds (H : Heap) (c : M.Config) (ts : Val) : Prop :=
  Shows H ts (.vec (List.ofFn fun i => (c.tape i).data))

/-- One step of the program does one step of the machine. -/
theorem round {c : M.Config} {H : Heap} {ts : Val} (h : Holds H c ts) {Q : Val → State → Prop}
    {t : Nat}
    (h0 : M.step c = none → ∀ v H' t', Shows H' v c.data → t' ≤ t + M.cost → Q v ⟨H', t'⟩)
    (h1 : ∀ c', M.step c = some (c', 1) → ∀ ts' H' t', Holds H' c' ts' → t' ≤ t + M.cost →
      Calls M.program 0 [.int c'.state.val, ts'] ⟨H', t'⟩ Q) :
    Calls M.program 0 [.int c.state.val, ts] ⟨H, t⟩ Q := by
  have hv : Makes M.program [.int c.state.val, ts] H (.var 1)
      (.vec (List.ofFn fun i => (c.tape i).data)) 1 := makes_var rfl h
  have ht (i : Fin M.tapes) : Makes M.program [.int c.state.val, ts] H (ref (.var 1) i.val)
      (c.tape i).data 3 := makes_ref hv (by simp)
  have hq : Makes M.program [.int c.state.val, ts] H (.var 0) (.int c.state.val) 1 :=
    makes_var rfl (by simp [Shows])
  have fin_val {n : Nat} (a : Fin (n + 1)) : fin n a.val = a := by
    simp [fin]
  -- the end, once everything is known
  have hleaf (s : State) (hs : H <+: s.heap)
      (hc : s.steps ≤ t + M.states * (1 + M.states + 3) + M.lookCost) :
      WP M.program [.int c.state.val, ts] (M.leaf c.state fun i => (c.tape i).head) s Q := by
    unfold leaf
    split
    · next hn =>
      refine (makes_vector (makes_cons hq (makes_cons hv makes_nil)) rfl s hs).mono ?_
      intro v u ⟨_, h3, h4⟩
      refine h0 (by simp [step, hn]) v u.heap u.steps h3 ?_
      simp only [List.length_cons, List.length_nil] at h4
      simp only [cost, leafCost]; omega
    · next q' w hn =>
      rw [wp_call, wpa_cons, wp_int, wpa_cons]
      refine (makes_vector (ds := List.ofFn fun i => ((c.tape i).act (w i).1 (w i).2).data)
        (makes_all (c := 55) (by simp) ?_) (by simp) _ hs).mono ?_
      · intro i e d h3 h4
        rw [List.getElem?_ofFn] at h3 h4
        split at h3
        · next hi =>
          simp only [hi, dite_true, Option.some.injEq] at h3 h4
          subst h3 h4
          exact makes_act (ht ⟨i, hi⟩) _ _
        · cases h3
      · intro v u ⟨_, h3, h4⟩
        rw [wpa_nil]
        refine h1 ⟨q', fun i => (c.tape i).act (w i).1 (w i).2⟩ (by simp [step, hn]) v u.heap _ h3 ?_
        simp only [List.length_ofFn, Expr.use] at h4
        simp only [Expr.use, cost, leafCost] at *; omega
  -- the symbols, one after another
  have hlook : ∀ (k : Nat) (a : Fin M.tapes → Fin (M.symbols + 1)) (s : State), k ≤ M.tapes →
      (∀ i : Fin M.tapes, k ≤ i.val → a i = (c.tape i).head) → H <+: s.heap →
      s.steps + k * (M.symbols * (3 + 2 + M.symbols + 3)) ≤
        t + M.states * (1 + M.states + 3) + M.lookCost →
      WP M.program [.int c.state.val, ts] (M.look c.state k a) s Q := by
    intro k
    induction k with
    | zero =>
      intro a s _ ha hs hc
      rw [look, show a = fun i => (c.tape i).head from funext fun i => ha i (Nat.zero_le _)]
      exact hleaf s hs (by omega)
    | succ k ih =>
      intro a s hk ha hs hc
      rw [look]
      refine wp_switch _ s (makes_ref (d := .int (c.tape ⟨k, hk⟩).head.val) (ht ⟨k, hk⟩) rfl)
        (Nat.le_of_lt_succ (Fin.isLt _)) hs fun u hu hc' => ?_
      rw [Nat.succ_mul] at hc
      refine ih _ u (by omega) (fun i hi => ?_) (hs.trans hu) (by omega)
      split
      · next h2 => subst h2; exact fin_val _
      · exact ha i (by omega)
  refine Calls.intro rfl rfl ?_
  refine wp_switch _ _ hq (Nat.le_of_lt_succ (Fin.isLt _)) (List.prefix_refl _) fun u hu hc => ?_
  simp only at hc
  rw [fin_val]
  exact hlook _ _ u (Nat.le_refl _) (fun i hi => absurd i.isLt (by omega)) hu
    (by simp only [lookCost]; omega)

theorem run_spec {c d : M.Config} {n : Nat} (h : Halts M.step c n d) :
    ∀ {H : Heap} {ts : Val} {t : Nat}, Holds H c ts →
      Calls M.program 0 [.int c.state.val, ts] ⟨H, t⟩ fun v s =>
        Shows s.heap v d.data ∧ s.steps ≤ t + M.cost * (n + 1) := by
  induction h with
  | stop h =>
    intro H ts t hc
    refine round hc (fun _ v H' t' h1 h2 => ⟨h1, by simp only at *; omega⟩) fun c' h1 => ?_
    rw [h] at h1; cases h1
  | step h _ ih =>
    intro H ts t hc
    refine round hc (fun h1 => ?_) fun c' h1 ts' H' t' h2 h3 => ?_
    · rw [h] at h1; cases h1
    · rw [h] at h1; cases h1
      refine (ih h2).mono fun v s ⟨h4, h5⟩ => ⟨h4, ?_⟩
      rw [show 1 + _ + 1 = (_ + 1) + 1 by rw [Nat.add_comm 1], Nat.mul_succ]
      omega

section
variable {p : Program} {g : List Info} {self : Nat} {names : List String} {e : Expr}

theorem fine_ref {i : Nat} (h : Fine p g self names e) : Fine p g self names (ref e i) :=
  fine_op (by simp [h, fine_int]) rfl (by simp)
theorem fine_first (h : Fine p g self names e) : Fine p g self names (first e) :=
  fine_ite h (fine_ref h) fine_int
theorem fine_rest (h : Fine p g self names e) : Fine p g self names (rest e) :=
  fine_ite h (fine_ref h) fine_bool
theorem fine_vector {es : List Expr} (h : ∀ e ∈ es, Fine p g self names e) :
    Fine p g self names (.op .vector es) := fine_op h rfl (by simp)
theorem fine_act {a : Nat} (h : Fine p g self names e) (m : Move) :
    Fine p g self names (act e a m) := by
  cases m <;> refine fine_vector ?_ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      fine_ref h, fine_first (fine_ref h), fine_rest (fine_ref h), fine_int, true_and, and_true]
  all_goals exact fine_vector (by simp [fine_ref h, fine_int])
end

theorem leaf_value (q a) : (M.leaf q a).value [] = true := by
  unfold leaf; split <;> simp [Expr.value]

theorem look_value (q k a) : (M.look q k a).value [] = true := by
  induction k generalizing a with
  | zero => exact leaf_value ..
  | succ k ih => exact switch_value fun j => ih _

theorem leaf_ok (g : List Info) (q a) :
    (M.leaf q a).ok M.program g 0 ["q", "tapes"] true = true := by
  have h0 : Fine M.program g 0 ["q", "tapes"] (.var 0) := fine_var (by simp)
  have h1 : Fine M.program g 0 ["q", "tapes"] (.var 1) := fine_var (by simp)
  unfold leaf; split
  · obtain ⟨-, -, h⟩ := fine_vector (es := [.var 0, .var 1])
      (List.forall_mem_cons.mpr ⟨h0, List.forall_mem_singleton.mpr h1⟩)
    simpa [Expr.ok] using h
  · next q' w _ =>
    have h2 := fine_vector (es := List.ofFn fun i => act (ref (.var 1) i.val) (w i).1.val (w i).2)
      (by simp only [List.mem_ofFn]; rintro e ⟨i, rfl⟩; exact fine_act (fine_ref h1) _)
    exact call_ok (List.forall_mem_cons.mpr ⟨fine_int, List.forall_mem_singleton.mpr h2⟩)
      (q := M.run) rfl rfl (.inr ⟨rfl, rfl⟩)

theorem look_ok (g : List Info) (q k a) :
    (M.look q k a).ok M.program g 0 ["q", "tapes"] true = true := by
  induction k generalizing a with
  | zero => exact leaf_ok ..
  | succ k ih => exact switch_ok (fine_ref (fine_ref (fine_var (by simp)))) fun j => ih _

/-- The program keeps to the rules of the language. -/
theorem valid (M : Turing) : M.program.valid = true := by
  have h1 : M.run.body.value [] = true := switch_value fun j => look_value ..
  have h2 (g) : M.run.body.ok M.program g 0 M.run.params true = true :=
    switch_ok (fine_var (by simp [run])) fun j => look_ok ..
  have h3 (g) : M.main.body.ok M.program g 1 M.main.params true = true := by
    have h0 : Fine M.program g 1 ["word"] (.var 0) := fine_var (by simp)
    have h4 := fine_vector (p := M.program) (g := g) (self := 1) (names := ["word"])
      (es := List.ofFn fun i : Fin M.tapes =>
        if i.val = 0 then .op .vector [.bool false, first (.var 0), rest (.var 0)]
        else .op .vector [.bool false, .int 0, .bool false])
      (by
        simp only [List.mem_ofFn]; rintro e ⟨i, rfl⟩
        split <;> exact fine_vector (by simp [fine_bool, fine_int, fine_first h0, fine_rest h0]))
    exact call_ok (List.forall_mem_cons.mpr ⟨fine_int, List.forall_mem_singleton.mpr h4⟩)
      (q := M.run) rfl rfl (.inl (by decide))
  have h4 : M.main.body.value [⟨true, M.run.body.writes []⟩] = true := by simp [main, Expr.value]
  have h5 : distinct [M.run.name, M.main.name] = true :=
    show distinct ["run", "start"] = true by decide
  have h6 : [M.run.name, M.main.name].all validName = true :=
    show ["run", "start"].all validName = true by decide
  have h7 : M.run.params.all validName = true ∧
    distinct ([M.run.name, M.main.name] ++ M.run.params) = true :=
    show ["q", "tapes"].all validName = true ∧ distinct ["run", "start", "q", "tapes"] = true by decide
  have h8 : M.main.params.all validName = true ∧
    distinct ([M.run.name, M.main.name] ++ M.main.params) = true :=
    show ["word"].all validName = true ∧ distinct ["run", "start", "word"] = true by decide
  simp only [Program.valid, program, Program.infos, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, List.nil_append, List.cons_append, h1, h4, h5, h6, List.length_cons,
    List.length_nil, List.getLast?_cons_cons, List.getLast?_singleton, Bool.and_true, Bool.true_and]
  simp only [show List.range (0 + 1 + 1) = [0, 1] from rfl, List.all_cons, List.all_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, h7, h8, Bool.and_true, Bool.true_and]
  exact Bool.and_eq_true _ _ ▸ ⟨h2 _, h3 _⟩

/-- **Every Turing machine can be copied step for step.** For each machine there is a program, and a
number `C` that depends only on the machine, with this property: if the machine stops on the word `x`
after `t` steps, then the program, given `x` as a linked list, answers with everything the machine
has on its tapes at the end, in at most `C * (t + 1)` steps. -/
theorem copies (M : Turing) : ∃ (p : Program) (C : Nat), p.valid = true ∧
    ∀ x t c, M.Stops x t c →
      p.Answers [.word x] fun d n => d = c.data ∧ n ≤ C * (t + 1) := by
  refine ⟨M.program, 18 * M.tapes + 5 + M.cost, M.valid, fun x t c h => ?_⟩
  obtain ⟨-, hs⟩ := putAll_spec [.word x] []
  simp only [Program.Answers]
  generalize putAll [Data.word x] [] = r at hs ⊢
  obtain ⟨vs, H⟩ := r
  simp only [ShowsAll] at hs
  obtain ⟨v, _, rfl, hv, rfl⟩ := hs
  refine Calls.intro rfl rfl ?_
  have hx : Makes M.program [v] H (.var 0) (.word x) 1 := makes_var rfl hv
  change WP _ _ (.call 0 _) _ _
  rw [wp_call, wpa_cons, wp_int, wpa_cons]
  refine (makes_vector (ds := List.ofFn fun i => ((M.start x).tape i).data)
    (makes_all (c := 17) (by simp) ?_) (by simp) _ (List.prefix_refl _)).mono ?_
  · intro i e d h3 h4
    rw [List.getElem?_ofFn] at h3 h4
    split at h3
    · next hi =>
      simp only [hi, dite_true, Option.some.injEq] at h3 h4
      subst h3 h4
      simp only [start]
      split
      · exact makes_vector (makes_cons makes_bool (makes_cons (makes_first hx)
          (makes_cons (makes_rest hx) makes_nil))) rfl
      · exact (makes_vector (makes_cons makes_bool (makes_cons makes_int
          (makes_cons makes_bool makes_nil))) rfl).le (by simp)
    · cases h3
  · intro w u ⟨_, h3, h4⟩
    rw [wpa_nil]
    refine (run_spec h (c := M.start x) h3).mono fun v s ⟨h5, h6⟩ => ⟨_, h5, rfl, ?_⟩
    simp only [List.length_ofFn, State.pay, Expr.use] at h4
    simp only [Expr.use] at h6
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left (18 * M.tapes + 5) (Nat.le_add_left 1 t)
    omega

end Turing
end BetterBound.Machines
