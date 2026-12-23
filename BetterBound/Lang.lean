import BetterBound.Runs

/-!
# The Scheme-like language

Programs are written in a small structured language and translated into machine
instructions. The language has no prices of its own (`$id-2781158505418289`):
its meaning is the machine code it translates to, and every construct costs
exactly the instructions that code executes. There is no separate compiler to
trust (`$id-0488754872838970`): `Stmt.compile` is a short definition, and the
lemmas in this file are theorems about the machine code it produces.

A statement is one of:

* a plain machine instruction (anything but a jump or `halt`);
* `seq a b`, `a` then `b`;
* `ite c t e`, if `c` then `t` else `e`;
* `loop c b`, while `c` repeat `b`.

A condition compares two registers holding numbers, for equality `(= a b)` or
inequality `(≠ a b)`. `program c` is `c` followed by `halt`.

The cost of each construct, beyond the statements inside it:

| Construct | Extra steps |
|---|---|
| `(if (= a b) t e)` | 1 if equal, 2 if not |
| `(if (≠ a b) t e)` | 2 if not equal, 1 if equal |
| `(while (≠ a b) body)` | 2 per round, 1 to leave |
| `(while (= a b) body)` | 2 per round, 2 to leave |

`Big c s t` says that running `c` from the data in state `s` ends with the data
in state `t`, its rules state the costs exactly, and `Big.sound` proves that the
machine code does exactly that. Proofs about programs reason with `Big`'s rules
and never need to look at jump targets.

## Syntax

`[bb| ... ]` writes a statement in Scheme-like syntax, once
`open BetterBound.Lang` is in effect:

```
[bb| (begin
       (vector-length 1 0)
       (const 2 0)
       (while (≠ 2 1)
         (vector-ref 3 0 2)
         (inc 2))) ]
```

The statement forms are `(const r n)`, `(inc r)`, `(dec r)`, `(copy dst src)`,
`(make-vector dst len)`, `(vector-ref dst v i)`, `(vector-set! v i b)`,
`(vector-length dst v)`, `(vector->number dst v)`, `(number->vector dst n)`,
`(begin s ...)`, `(if c t e)`, `(when c s ...)`, `(while c s ...)` and
`(repeat k s)`, which writes `s` out `k` times. Registers are numbers.
-/

namespace BetterBound.Lang

/-- A condition on two registers that hold numbers. -/
inductive Cond where
  | eq (a b : Reg)
  | ne (a b : Reg)
  deriving DecidableEq, Repr

/-- A statement of the language. -/
inductive Stmt where
  | skip
  | instr (i : Instr)
  | seq (a b : Stmt)
  | ite (c : Cond) (t e : Stmt)
  | loop (c : Cond) (body : Stmt)
  deriving Repr

/-- Statements one after another. -/
def Stmt.block : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (Stmt.block ss)

/-- A statement written out `k` times. -/
def Stmt.rep : Nat → Stmt → Stmt
  | 0, _ => .skip
  | k + 1, s => .seq s (Stmt.rep k s)

end Lang

/-- Instructions that are not jumps and do not halt. -/
def Instr.isPlain : Instr → Bool
  | .jmp _ | .jeq _ _ _ | .halt => false
  | _ => true

namespace Lang

/-- The number of machine instructions a statement translates to. -/
def Stmt.size : Stmt → Nat
  | .skip => 0
  | .instr _ => 1
  | .seq a b => a.size + b.size
  | .ite _ t e => t.size + e.size + 2
  | .loop (.eq _ _) b => b.size + 3
  | .loop (.ne _ _) b => b.size + 2

/-- The machine code of a statement placed at instruction `o`. -/
def Stmt.compile : Stmt → Nat → Program
  | .skip, _ => []
  | .instr i, _ => [i]
  | .seq a b, o => a.compile o ++ b.compile (o + a.size)
  | .ite (.eq x y) t e, o =>
    .jeq x y (o + e.size + 2) ::
      (e.compile (o + 1) ++ .jmp (o + e.size + t.size + 2) :: t.compile (o + e.size + 2))
  | .ite (.ne x y) t e, o =>
    .jeq x y (o + t.size + 2) ::
      (t.compile (o + 1) ++ .jmp (o + t.size + e.size + 2) :: e.compile (o + t.size + 2))
  | .loop (.eq x y) b, o =>
    .jeq x y (o + 2) :: .jmp (o + b.size + 3) :: (b.compile (o + 2) ++ [.jmp o])
  | .loop (.ne x y) b, o =>
    .jeq x y (o + b.size + 2) :: (b.compile (o + 1) ++ [.jmp o])

/-- A whole program: the statement, then `halt`. -/
def program (c : Stmt) : Program := c.compile 0 ++ [.halt]

theorem Stmt.length_compile (c : Stmt) (o : Nat) : (c.compile o).length = c.size := by
  induction c generalizing o with
  | skip => rfl
  | instr => rfl
  | seq a b iha ihb => simp [compile, size, iha, ihb]
  | ite c t e iht ihe =>
    cases c <;> simp [compile, size, iht, ihe] <;> omega
  | loop c b ih =>
    cases c <;> simp [compile, size, ih] <;> omega

/-! ## Big-step rules -/

/-- `s` after paying `k` more steps. -/
def tick (s : State) (k : Nat) : State := { s with steps := s.steps + k }

@[simp] theorem tick_regs (s : State) (k : Nat) : (tick s k).regs = s.regs := rfl
@[simp] theorem tick_heap (s : State) (k : Nat) : (tick s k).heap = s.heap := rfl
@[simp] theorem tick_steps (s : State) (k : Nat) : (tick s k).steps = s.steps + k := rfl
@[simp] theorem tick_status (s : State) (k : Nat) : (tick s k).status = s.status := rfl

/-- `Big c s t`: running `c` from the data of `s` ends with the data of `t`,
without a fault. The position in the program is not part of it. -/
inductive Big : Stmt → State → State → Prop
  | skip (s : State) : Big .skip s s
  | instr (i : Instr) (s : State) : i.isPlain = true → (exec i s).status = .running →
      Big (.instr i) s (exec i s)
  | seq {a b : Stmt} {s u t : State} : Big a s u → Big b u t → Big (.seq a b) s t
  | ite_eq_true {x y : Reg} {t e : Stmt} {s r : State} {m n : Nat} :
      s.regs x = .num m → s.regs y = .num n → m = n →
      Big t (tick s 1) r → Big (.ite (.eq x y) t e) s r
  | ite_eq_false {x y : Reg} {t e : Stmt} {s r : State} {m n : Nat} :
      s.regs x = .num m → s.regs y = .num n → m ≠ n →
      Big e (tick s 1) r → Big (.ite (.eq x y) t e) s (tick r 1)
  | ite_ne_true {x y : Reg} {t e : Stmt} {s r : State} {m n : Nat} :
      s.regs x = .num m → s.regs y = .num n → m ≠ n →
      Big t (tick s 1) r → Big (.ite (.ne x y) t e) s (tick r 1)
  | ite_ne_false {x y : Reg} {t e : Stmt} {s r : State} {m n : Nat} :
      s.regs x = .num m → s.regs y = .num n → m = n →
      Big e (tick s 1) r → Big (.ite (.ne x y) t e) s r
  | loop_eq_done {x y : Reg} {b : Stmt} {s : State} {m n : Nat} :
      s.status = .running → s.regs x = .num m → s.regs y = .num n → m ≠ n →
      Big (.loop (.eq x y) b) s (tick s 2)
  | loop_eq_step {x y : Reg} {b : Stmt} {s u t : State} {m n : Nat} :
      s.regs x = .num m → s.regs y = .num n → m = n →
      Big b (tick s 1) u → Big (.loop (.eq x y) b) (tick u 1) t →
      Big (.loop (.eq x y) b) s t
  | loop_ne_done {x y : Reg} {b : Stmt} {s : State} {m n : Nat} :
      s.status = .running → s.regs x = .num m → s.regs y = .num n → m = n →
      Big (.loop (.ne x y) b) s (tick s 1)
  | loop_ne_step {x y : Reg} {b : Stmt} {s u t : State} {m n : Nat} :
      s.regs x = .num m → s.regs y = .num n → m ≠ n →
      Big b (tick s 1) u → Big (.loop (.ne x y) b) (tick u 1) t →
      Big (.loop (.ne x y) b) s t

/-! ## The machine code does what `Big` says -/

/-- The instructions `l` sit in `p` from position `o` on. -/
def CodeAt (p : Program) (o : Nat) (l : Program) : Prop :=
  ∀ i (h : i < l.length), p[o + i]? = some l[i]

theorem CodeAt.append {p : Program} {o : Nat} {l₁ l₂ : Program}
    (h : CodeAt p o (l₁ ++ l₂)) : CodeAt p o l₁ ∧ CodeAt p (o + l₁.length) l₂ := by
  constructor
  · intro i hi
    have := h i (by simp; omega)
    rwa [List.getElem_append_left hi] at this
  · intro i hi
    have := h (l₁.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simpa [Nat.add_assoc] using this

theorem CodeAt.cons {p : Program} {o : Nat} {a : Instr} {l : Program}
    (h : CodeAt p o (a :: l)) : p[o]? = some a ∧ CodeAt p (o + 1) l := by
  constructor
  · exact h 0 (by simp)
  · intro i hi
    have := h (i + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem CodeAt.of_eq {p : Program} {o o' : Nat} {l : Program} (h : CodeAt p o l)
    (he : o = o') : CodeAt p o' l := he ▸ h

theorem run_cons {p : Program} {s s' t : State} {n : Nat} (h : step p s = s')
    (h' : run p n s' = t) : run p (n + 1) s = t := by
  rw [run_succ, h, h']

theorem run_app {p : Program} {s u t : State} {m n : Nat} (h : run p m s = u)
    (h' : run p n u = t) : run p (m + n) s = t := by
  rw [run_add, h, h']

end Lang

/-- A state moved to instruction `o`. -/
def State.at (s : State) (o : Nat) : State := { s with pc := o }

@[simp] theorem State.at_pc (s : State) (o : Nat) : (s.at o).pc = o := rfl
@[simp] theorem State.at_status (s : State) (o : Nat) : (s.at o).status = s.status := rfl
@[simp] theorem State.at_regs (s : State) (o : Nat) : (s.at o).regs = s.regs := rfl
@[simp] theorem State.at_heap (s : State) (o : Nat) : (s.at o).heap = s.heap := rfl
@[simp] theorem State.at_steps (s : State) (o : Nat) : (s.at o).steps = s.steps := rfl
@[simp] theorem State.at_at (s : State) (o o' : Nat) : (s.at o).at o' = s.at o' := rfl

namespace Lang

/-- A plain instruction does the same wherever it is, and moves on by one. -/
theorem exec_at (i : Instr) (s : State) (o : Nat) (hp : i.isPlain = true)
    (h : (exec i s).status = .running) : exec i (s.at o) = (exec i s).at (o + 1) := by
  cases i <;> simp only [Instr.isPlain] at hp <;>
    simp only [exec, State.cells?, State.at, State.next, State.fault] at h ⊢ <;>
    (repeat' split) <;> simp_all

theorem Big.running {c : Stmt} {s t : State} (h : Big c s t) (hs : s.status = .running) :
    t.status = .running := by
  induction h with
  | skip => exact hs
  | instr _ _ _ h => exact h
  | seq _ _ iha ihb => exact ihb (iha hs)
  | ite_eq_true _ _ _ _ ih => exact ih hs
  | ite_eq_false _ _ _ _ ih => exact ih hs
  | ite_ne_true _ _ _ _ ih => exact ih hs
  | ite_ne_false _ _ _ _ ih => exact ih hs
  | loop_eq_done h => exact h
  | loop_eq_step _ _ _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ hs)
  | loop_ne_done h => exact h
  | loop_ne_step _ _ _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ hs)

private theorem step_jeq_eq {p : Program} {s : State} {o x y tgt m n : Nat}
    (hc : p[o]? = some (.jeq x y tgt)) (hs : s.status = .running)
    (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m = n) :
    step p (s.at o) = (tick s 1).at tgt := by
  simp [step, hs, hc, exec, hx, hy, h, State.at, tick]

private theorem step_jeq_ne {p : Program} {s : State} {o x y tgt m n : Nat}
    (hc : p[o]? = some (.jeq x y tgt)) (hs : s.status = .running)
    (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m ≠ n) :
    step p (s.at o) = (tick s 1).at (o + 1) := by
  simp [step, hs, hc, exec, hx, hy, h, State.at, tick, State.next]

private theorem step_jmp {p : Program} {s : State} {o tgt : Nat}
    (hc : p[o]? = some (.jmp tgt)) (hs : s.status = .running) :
    step p (s.at o) = (tick s 1).at tgt := by
  simp [step, hs, hc, exec, State.at, tick]

/-- The machine code of `c` does what `Big c` says, wherever it is placed. -/
theorem Big.sound {c : Stmt} {s t : State} (h : Big c s t) :
    ∀ (p : Program) (o : Nat), CodeAt p o (c.compile o) → s.status = .running →
      ∃ n, run p n (s.at o) = t.at (o + c.size) := by
  induction h with
  | skip s => intro p o _ _; exact ⟨0, by simp [Stmt.size]⟩
  | instr i s hp hr =>
    intro p o hc hs
    have hc' : p[o]? = some i := hc 0 (by simp [Stmt.compile])
    refine ⟨0 + 1, run_cons ?_ rfl⟩
    simp only [step, State.at_status, hs, State.at_pc, hc', Stmt.size]
    exact exec_at i s o hp hr
  | @seq a b s u t ha hb iha ihb =>
    intro p o hc hs
    obtain ⟨hca, hcb⟩ := CodeAt.append hc
    rw [Stmt.length_compile] at hcb
    obtain ⟨n₁, h₁⟩ := iha p o hca hs
    obtain ⟨n₂, h₂⟩ := ihb p (o + a.size) hcb (ha.running hs)
    refine ⟨n₁ + n₂, run_app h₁ ?_⟩
    rw [h₂, Stmt.size, Nat.add_assoc]
  | @ite_eq_true x y t e s r m n hx hy hmn ht ih =>
    intro p o hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨-, hc⟩ := CodeAt.append hc
    obtain ⟨-, hc⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hc
    obtain ⟨n₁, h₁⟩ := ih p (o + e.size + 2) (hc.of_eq (by omega)) hs
    refine ⟨n₁ + 1, run_cons (step_jeq_eq hj hs hx hy hmn) ?_⟩
    rw [h₁, Stmt.size]
    congr 1; omega
  | @ite_eq_false x y t e s r m n hx hy hmn he ih =>
    intro p o hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨hce, hc⟩ := CodeAt.append hc
    obtain ⟨hjmp, -⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hjmp
    obtain ⟨n₁, h₁⟩ := ih p (o + 1) hce hs
    refine ⟨(n₁ + (0 + 1)) + 1, run_cons (step_jeq_ne hj hs hx hy hmn)
      (run_app h₁ (run_cons (step_jmp hjmp (he.running hs)) ?_))⟩
    simp only [run_zero, Stmt.size]
    congr 1; omega
  | @ite_ne_true x y t e s r m n hx hy hmn ht ih =>
    intro p o hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨hct, hc⟩ := CodeAt.append hc
    obtain ⟨hjmp, -⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hjmp
    obtain ⟨n₁, h₁⟩ := ih p (o + 1) hct hs
    refine ⟨(n₁ + (0 + 1)) + 1, run_cons (step_jeq_ne hj hs hx hy hmn)
      (run_app h₁ (run_cons (step_jmp hjmp (ht.running hs)) ?_))⟩
    simp only [run_zero, Stmt.size]
    congr 1; omega
  | @ite_ne_false x y t e s r m n hx hy hmn he ih =>
    intro p o hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨-, hc⟩ := CodeAt.append hc
    obtain ⟨-, hc⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hc
    obtain ⟨n₁, h₁⟩ := ih p (o + t.size + 2) (hc.of_eq (by omega)) hs
    refine ⟨n₁ + 1, run_cons (step_jeq_eq hj hs hx hy hmn) ?_⟩
    rw [h₁, Stmt.size]
    congr 1; omega
  | @loop_eq_done x y b s m n hs0 hx hy hmn =>
    intro p o hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨hjmp, -⟩ := CodeAt.cons hc
    refine ⟨(0 + 1) + 1, run_cons (step_jeq_ne hj hs hx hy hmn)
      (run_cons (step_jmp hjmp hs) ?_)⟩
    simp [tick, State.at, Stmt.size, Nat.add_assoc]
  | @loop_eq_step x y b s u t m n hx hy hmn hb hl ihb ihl =>
    intro p o hc hs
    have hc0 := hc
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨-, hc⟩ := CodeAt.cons hc
    obtain ⟨hcb, hc⟩ := CodeAt.append hc
    obtain ⟨hjmp, -⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hjmp
    obtain ⟨n₁, h₁⟩ := ihb p (o + 2) (hcb.of_eq (by omega)) hs
    have hu := hb.running hs
    obtain ⟨n₂, h₂⟩ := ihl p o hc0 hu
    refine ⟨(n₁ + (n₂ + 1)) + 1, run_cons (step_jeq_eq hj hs hx hy hmn)
      (run_app h₁ (run_cons (step_jmp (by rw [← hjmp]) hu) h₂))⟩
  | @loop_ne_done x y b s m n hs0 hx hy hmn =>
    intro p o hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, -⟩ := CodeAt.cons hc
    exact ⟨0 + 1, run_cons (step_jeq_eq hj hs hx hy hmn) (by simp [Stmt.size, Nat.add_assoc])⟩
  | @loop_ne_step x y b s u t m n hx hy hmn hb hl ihb ihl =>
    intro p o hc hs
    have hc0 := hc
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨hcb, hc⟩ := CodeAt.append hc
    obtain ⟨hjmp, -⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hjmp
    obtain ⟨n₁, h₁⟩ := ihb p (o + 1) hcb hs
    have hu := hb.running hs
    obtain ⟨n₂, h₂⟩ := ihl p o hc0 hu
    exact ⟨(n₁ + (n₂ + 1)) + 1, run_cons (step_jeq_ne hj hs hx hy hmn)
      (run_app h₁ (run_cons (step_jmp hjmp hu) h₂))⟩

/-- Running a whole program: if `Big c s t`, the program `c` then `halt` halts
from `s` with the data of `t`, having paid one more step for `halt`. -/
theorem program_run {c : Stmt} {s t : State} (h : Big c s t) (hpc : s.pc = 0)
    (hs : s.status = .running) :
    ∃ n, (run (program c) n s).status = .halted ∧
      (run (program c) n s).steps = t.steps + 1 ∧
      (run (program c) n s).regs = t.regs ∧ (run (program c) n s).heap = t.heap := by
  have hc : CodeAt (program c) 0 (c.compile 0) := by
    intro i hi
    simp only [Nat.zero_add, program]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  obtain ⟨n, hn⟩ := h.sound (program c) 0 hc hs
  have hs0 : s.at 0 = s := by cases s; simp_all [State.at]
  rw [hs0] at hn
  have hhalt : (program c)[c.size]? = some .halt := by
    simp [program, Stmt.length_compile]
  have ht := h.running hs
  refine ⟨n + 1, ?_⟩
  rw [run_add, hn]
  simp [run, step, ht, hhalt, exec, State.at]

/-! ## Rules for straight-line code -/

theorem Big.block_nil (s : State) : Big (Stmt.block []) s s := Big.skip s

theorem Big.block_cons {c : Stmt} {cs : List Stmt} {s u t : State}
    (h₁ : Big c s u) (h₂ : Big (Stmt.block cs) u t) : Big (Stmt.block (c :: cs)) s t := by
  cases cs with
  | nil => cases h₂; simpa [Stmt.block] using h₁
  | cons c' cs => exact Big.seq h₁ h₂

theorem Big.block_cons_inv {c : Stmt} {cs : List Stmt} {s t : State}
    (h : Big (Stmt.block (c :: cs)) s t) : ∃ u, Big c s u ∧ Big (Stmt.block cs) u t := by
  cases cs with
  | nil => exact ⟨t, h, Big.skip t⟩
  | cons c' cs =>
    cases h with
    | seq h₁ h₂ => exact ⟨_, h₁, h₂⟩

theorem Big.block_append {l₁ l₂ : List Stmt} {s u t : State}
    (h₁ : Big (Stmt.block l₁) s u) (h₂ : Big (Stmt.block l₂) u t) :
    Big (Stmt.block (l₁ ++ l₂)) s t := by
  induction l₁ generalizing s with
  | nil => cases h₁; exact h₂
  | cons c cs ih =>
    obtain ⟨m, hm, hr⟩ := Big.block_cons_inv h₁
    exact Big.block_cons hm (ih hr)

theorem Big.rep_succ {k : Nat} {c : Stmt} {s u t : State}
    (h₁ : Big c s u) (h₂ : Big (Stmt.rep k c) u t) : Big (Stmt.rep (k + 1) c) s t :=
  Big.seq h₁ h₂

/-! ## Syntax -/

/-- Statements in Scheme-like syntax. -/
declare_syntax_cat bbstmt
/-- Conditions in Scheme-like syntax. -/
declare_syntax_cat bbcond

scoped syntax "(" "=" term:max term:max ")" : bbcond
scoped syntax "(" "≠" term:max term:max ")" : bbcond

scoped syntax "(" &"const" term:max term:max ")" : bbstmt
scoped syntax "(" &"inc" term:max ")" : bbstmt
scoped syntax "(" &"dec" term:max ")" : bbstmt
scoped syntax "(" &"copy" term:max term:max ")" : bbstmt
scoped syntax "(" "make-vector" term:max term:max ")" : bbstmt
scoped syntax "(" "vector-ref" term:max term:max term:max ")" : bbstmt
scoped syntax "(" "vector-set!" term:max term:max term:max ")" : bbstmt
scoped syntax "(" "vector-length" term:max term:max ")" : bbstmt
scoped syntax "(" "vector->number" term:max term:max ")" : bbstmt
scoped syntax "(" "number->vector" term:max term:max ")" : bbstmt
scoped syntax "(" &"begin" bbstmt* ")" : bbstmt
scoped syntax "(" "if" bbcond bbstmt bbstmt ")" : bbstmt
scoped syntax "(" &"when" bbcond bbstmt* ")" : bbstmt
scoped syntax "(" "while" bbcond bbstmt* ")" : bbstmt
scoped syntax "(" "repeat" term:max bbstmt ")" : bbstmt
/-- Splice a statement written in Lean. -/
scoped syntax "(" &"lean" term ")" : bbstmt

/-- A statement in Scheme-like syntax. -/
scoped syntax "[bb|" bbstmt "]" : term
/-- A condition in Scheme-like syntax. -/
scoped syntax "[bbc|" bbcond "]" : term

macro_rules
  | `([bbc| (= $a $b)]) => `(Cond.eq $a $b)
  | `([bbc| (≠ $a $b)]) => `(Cond.ne $a $b)

macro_rules
  | `([bb| (const $r $n)]) => `(Stmt.instr (Instr.const $r $n))
  | `([bb| (inc $r)]) => `(Stmt.instr (Instr.inc $r))
  | `([bb| (dec $r)]) => `(Stmt.instr (Instr.dec $r))
  | `([bb| (copy $d $s)]) => `(Stmt.instr (Instr.copy $d $s))
  | `([bb| (make-vector $d $n)]) => `(Stmt.instr (Instr.mkvec $d $n))
  | `([bb| (vector-ref $d $v $i)]) => `(Stmt.instr (Instr.read $d $v $i))
  | `([bb| (vector-set! $v $i $b)]) => `(Stmt.instr (Instr.write $v $i $b))
  | `([bb| (vector-length $d $v)]) => `(Stmt.instr (Instr.len $d $v))
  | `([bb| (vector->number $d $v)]) => `(Stmt.instr (Instr.toNum $d $v))
  | `([bb| (number->vector $d $n)]) => `(Stmt.instr (Instr.toBits $d $n))
  | `([bb| (lean $t)]) => `(($t : Stmt))
  | `([bb| (begin $ss*)]) => do
    let ts ← ss.mapM fun s => `([bb| $s])
    `(Stmt.block [$ts,*])
  | `([bb| (if $c $t $e)]) => `(Stmt.ite [bbc| $c] [bb| $t] [bb| $e])
  | `([bb| (when $c $ss*)]) => do
    let ts ← ss.mapM fun s => `([bb| $s])
    `(Stmt.ite [bbc| $c] (Stmt.block [$ts,*]) Stmt.skip)
  | `([bb| (while $c $ss*)]) => do
    let ts ← ss.mapM fun s => `([bb| $s])
    `(Stmt.loop [bbc| $c] (Stmt.block [$ts,*]))
  | `([bb| (repeat $k $s)]) => `(Stmt.rep $k [bb| $s])

end BetterBound.Lang
