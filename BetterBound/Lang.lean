import BetterBound.Runs

/-!
# The structured language

This is the structured core that Scheme programs (`BetterBound.Scheme`) are
translated into, and that proofs reason about. Every submission is a Scheme
program (`$id-4920615387310264`); a list of raw machine instructions is not
one. The
language has no prices of its own (`$id-2781158505418289`): its meaning is the
machine code it translates to, and every construct costs exactly the
instructions that code executes. There is no separate compiler to trust
(`$id-0488754872838970`): `Stmt.compile` is a short definition, and the lemmas
in this file are theorems about the machine code it produces.

A statement is one of:

* an operation (`Op`): any machine instruction except a jump or `halt`;
* `seq a b`, `a` then `b`;
* `ite c t e`, if `c` then `t` else `e`;
* `loop c b`, while `c` repeat `b`;
* `fix b` with `again` inside it: run `b`, and each `again` starts `b` over
  from the top. A path through `b` that ends without `again` leaves `fix b`.
  This is a procedure that calls itself in tail position.

So a program's control flow is always the language's own. A condition compares
two registers holding numbers, for equality `(= a b)` or inequality
`(not (= a b))`.

The cost of each construct, beyond the statements inside it:

| Construct | Extra steps |
|---|---|
| `ite (eq a b) t e` | 1 if equal, 2 if not |
| `ite (ne a b) t e` | 2 if not equal, 1 if equal |
| `loop (ne a b) body` | 2 per round, 1 to leave |
| `loop (eq a b) body` | 2 per round, 2 to leave |
| `fix b` | 0 |
| `again` | 1 (a jump back to the top of `fix`) |

A branch of `ite` that ends with `again` does not pay the jump past the other
branch, because it jumps to the top instead. So
`fix (ite (ne a b) (seq body again) skip)` costs the same as
`loop (ne a b) body`: 2 per round and 1 to leave.

`Big c s t` says that running `c` from the data in state `s` ends with the data
in state `t`, its rules state the costs exactly, and `Big.sound` proves that the
machine code does exactly that. `BigK c s t true` says the same for a run of `c`
that ends at an `again`; `Big` is `BigK` with `false`. Proofs about programs reason with `Big`'s rules
and never need to look at jump targets.

-/

namespace BetterBound.Lang

/-- An operation that does one thing to the data: anything the machine does
except jumping and halting. Only these can appear in a program, so a program's
control flow is always the language's own `if` and `while`. -/
inductive Op where
  | const (dst : Reg) (n : Nat)
  | inc (r : Reg)
  | dec (r : Reg)
  | copy (dst src : Reg)
  | mkvec (dst len : Reg)
  | read (dst v i : Reg)
  | write (v i b : Reg)
  | len (dst v : Reg)
  | toNum (dst v : Reg)
  | toBits (dst src : Reg)
  deriving DecidableEq, Repr

/-- The machine instruction an operation is. -/
@[simp] def Op.instr : Op → Instr
  | .const d n => .const d n
  | .inc r => .inc r
  | .dec r => .dec r
  | .copy d s => .copy d s
  | .mkvec d l => .mkvec d l
  | .read d v i => .read d v i
  | .write v i b => .write v i b
  | .len d v => .len d v
  | .toNum d v => .toNum d v
  | .toBits d s => .toBits d s

/-- A condition on two registers that hold numbers. -/
inductive Cond where
  | eq (a b : Reg)
  | ne (a b : Reg)
  deriving DecidableEq, Repr

/-- A statement of the language. -/
inductive Stmt where
  | skip
  | op (o : Op)
  | seq (a b : Stmt)
  | ite (c : Cond) (t e : Stmt)
  | loop (c : Cond) (body : Stmt)
  | fix (body : Stmt)
  | again
  deriving DecidableEq, Repr

/-- Statements one after another. -/
def Stmt.block : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (Stmt.block ss)

/-- A statement written out `k` times. -/
def Stmt.rep : Nat → Stmt → Stmt
  | 0, _ => .skip
  | k + 1, s => .seq s (Stmt.rep k s)

/-- The number of machine instructions a statement translates to. -/
def Stmt.size : Stmt → Nat
  | .skip => 0
  | .op _ => 1
  | .seq a b => a.size + b.size
  | .ite _ t e => t.size + e.size + 2
  | .loop (.eq _ _) b => b.size + 3
  | .loop (.ne _ _) b => b.size + 2
  | .fix b => b.size
  | .again => 1

/-- The machine code of a statement placed at instruction `o`. -/
def Stmt.compile : Stmt → Nat → Nat → Program
  | .skip, _, _ => []
  | .op o, _, _ => [o.instr]
  | .seq a b, o, top => a.compile o top ++ b.compile (o + a.size) top
  | .ite (.eq x y) t e, o, top =>
    .jeq x y (o + e.size + 2) ::
      (e.compile (o + 1) top ++ .jmp (o + e.size + t.size + 2) :: t.compile (o + e.size + 2) top)
  | .ite (.ne x y) t e, o, top =>
    .jeq x y (o + t.size + 2) ::
      (t.compile (o + 1) top ++ .jmp (o + t.size + e.size + 2) :: e.compile (o + t.size + 2) top)
  | .loop (.eq x y) b, o, top =>
    .jeq x y (o + 2) :: .jmp (o + b.size + 3) :: (b.compile (o + 2) top ++ [.jmp o])
  | .loop (.ne x y) b, o, top =>
    .jeq x y (o + b.size + 2) :: (b.compile (o + 1) top ++ [.jmp o])
  | .fix b, o, _ => b.compile o o
  | .again, _, top => [.jmp top]

/-- A whole program: the statement, then `halt`. -/
def program (c : Stmt) : Program := c.compile 0 0 ++ [.halt]

theorem Stmt.length_compile (c : Stmt) (o top : Nat) : (c.compile o top).length = c.size := by
  induction c generalizing o top with
  | skip => rfl
  | op => rfl
  | seq a b iha ihb => simp [compile, size, iha, ihb]
  | ite c t e iht ihe =>
    cases c <;> simp [compile, size, iht, ihe] <;> omega
  | loop c b ih =>
    cases c <;> simp [compile, size, ih] <;> omega
  | fix b ih => simp [compile, size, ih]
  | again => rfl

/-! ## Big-step rules -/

/-- `s` after paying `k` more steps. -/
def tick (s : State) (k : Nat) : State := { s with steps := s.steps + k }

@[simp] theorem tick_regs (s : State) (k : Nat) : (tick s k).regs = s.regs := rfl
@[simp] theorem tick_heap (s : State) (k : Nat) : (tick s k).heap = s.heap := rfl
@[simp] theorem tick_steps (s : State) (k : Nat) : (tick s k).steps = s.steps + k := rfl
@[simp] theorem tick_status (s : State) (k : Nat) : (tick s k).status = s.status := rfl

/-- After a branch of `ite` that is placed first in the code: the jump past the
other branch costs one step, unless the branch ended at `again`. -/
def past (k : Bool) (r : State) : State := if k then r else tick r 1

@[simp] theorem past_false (r : State) : past false r = tick r 1 := rfl
@[simp] theorem past_true (r : State) : past true r = r := rfl

/-- `BigK c s t k`: running `c` from the data of `s` ends with the data of `t`,
without a fault, at the end of `c` if `k` is `false` and at an `again` if `k` is
`true`. The position in the program is not part of it. -/
inductive BigK : Stmt → State → State → Bool → Prop
  | skip (s : State) : BigK .skip s s false
  | op (o : Op) (s : State) : (exec o.instr s).status = .running →
      BigK (.op o) s (exec o.instr s) false
  | seq {a b : Stmt} {s u t : State} {k : Bool} :
      BigK a s u false → BigK b u t k → BigK (.seq a b) s t k
  | seq_again {a b : Stmt} {s t : State} : BigK a s t true → BigK (.seq a b) s t true
  | ite_eq_true {x y : Reg} {t e : Stmt} {s r : State} {m n : Int} {k : Bool} :
      s.regs x = .num m → s.regs y = .num n → m = n →
      BigK t (tick s 1) r k → BigK (.ite (.eq x y) t e) s r k
  | ite_eq_false {x y : Reg} {t e : Stmt} {s r : State} {m n : Int} {k : Bool} :
      s.regs x = .num m → s.regs y = .num n → m ≠ n →
      BigK e (tick s 1) r k → BigK (.ite (.eq x y) t e) s (past k r) k
  | ite_ne_true {x y : Reg} {t e : Stmt} {s r : State} {m n : Int} {k : Bool} :
      s.regs x = .num m → s.regs y = .num n → m ≠ n →
      BigK t (tick s 1) r k → BigK (.ite (.ne x y) t e) s (past k r) k
  | ite_ne_false {x y : Reg} {t e : Stmt} {s r : State} {m n : Int} {k : Bool} :
      s.regs x = .num m → s.regs y = .num n → m = n →
      BigK e (tick s 1) r k → BigK (.ite (.ne x y) t e) s r k
  | loop_eq_done {x y : Reg} {b : Stmt} {s : State} {m n : Int} :
      s.status = .running → s.regs x = .num m → s.regs y = .num n → m ≠ n →
      BigK (.loop (.eq x y) b) s (tick s 2) false
  | loop_eq_step {x y : Reg} {b : Stmt} {s u t : State} {m n : Int} :
      s.regs x = .num m → s.regs y = .num n → m = n →
      BigK b (tick s 1) u false → BigK (.loop (.eq x y) b) (tick u 1) t false →
      BigK (.loop (.eq x y) b) s t false
  | loop_ne_done {x y : Reg} {b : Stmt} {s : State} {m n : Int} :
      s.status = .running → s.regs x = .num m → s.regs y = .num n → m = n →
      BigK (.loop (.ne x y) b) s (tick s 1) false
  | loop_ne_step {x y : Reg} {b : Stmt} {s u t : State} {m n : Int} :
      s.regs x = .num m → s.regs y = .num n → m ≠ n →
      BigK b (tick s 1) u false → BigK (.loop (.ne x y) b) (tick u 1) t false →
      BigK (.loop (.ne x y) b) s t false
  | fix_done {b : Stmt} {s t : State} : BigK b s t false → BigK (.fix b) s t false
  | fix_again {b : Stmt} {s u t : State} :
      BigK b s u true → BigK (.fix b) u t false → BigK (.fix b) s t false
  | again (s : State) : s.status = .running → BigK .again s (tick s 1) true

/-- `Big c s t`: running `c` from the data of `s` ends with the data of `t`,
without a fault, at the end of `c`. -/
abbrev Big (c : Stmt) (s t : State) : Prop := BigK c s t false

theorem Big.skip (s : State) : Big .skip s s := BigK.skip s
theorem Big.op (o : Op) (s : State) (h : (exec o.instr s).status = .running) :
    Big (.op o) s (exec o.instr s) := BigK.op o s h
theorem Big.seq {a b : Stmt} {s u t : State} (h₁ : Big a s u) (h₂ : Big b u t) :
    Big (.seq a b) s t := BigK.seq h₁ h₂
theorem Big.ite_eq_true {x y : Reg} {t e : Stmt} {s r : State} {m n : Int}
    (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m = n)
    (ht : Big t (tick s 1) r) : Big (.ite (.eq x y) t e) s r := BigK.ite_eq_true hx hy h ht
theorem Big.ite_eq_false {x y : Reg} {t e : Stmt} {s r : State} {m n : Int}
    (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m ≠ n)
    (he : Big e (tick s 1) r) : Big (.ite (.eq x y) t e) s (tick r 1) :=
  BigK.ite_eq_false hx hy h he
theorem Big.ite_ne_true {x y : Reg} {t e : Stmt} {s r : State} {m n : Int}
    (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m ≠ n)
    (ht : Big t (tick s 1) r) : Big (.ite (.ne x y) t e) s (tick r 1) :=
  BigK.ite_ne_true hx hy h ht
theorem Big.ite_ne_false {x y : Reg} {t e : Stmt} {s r : State} {m n : Int}
    (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m = n)
    (he : Big e (tick s 1) r) : Big (.ite (.ne x y) t e) s r := BigK.ite_ne_false hx hy h he
theorem Big.loop_eq_done {x y : Reg} {b : Stmt} {s : State} {m n : Int}
    (hs : s.status = .running) (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m ≠ n) :
    Big (.loop (.eq x y) b) s (tick s 2) := BigK.loop_eq_done hs hx hy h
theorem Big.loop_eq_step {x y : Reg} {b : Stmt} {s u t : State} {m n : Int}
    (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m = n)
    (hb : Big b (tick s 1) u) (hl : Big (.loop (.eq x y) b) (tick u 1) t) :
    Big (.loop (.eq x y) b) s t := BigK.loop_eq_step hx hy h hb hl
theorem Big.loop_ne_done {x y : Reg} {b : Stmt} {s : State} {m n : Int}
    (hs : s.status = .running) (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m = n) :
    Big (.loop (.ne x y) b) s (tick s 1) := BigK.loop_ne_done hs hx hy h
theorem Big.loop_ne_step {x y : Reg} {b : Stmt} {s u t : State} {m n : Int}
    (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m ≠ n)
    (hb : Big b (tick s 1) u) (hl : Big (.loop (.ne x y) b) (tick u 1) t) :
    Big (.loop (.ne x y) b) s t := BigK.loop_ne_step hx hy h hb hl
theorem Big.fix_done {b : Stmt} {s t : State} (h : Big b s t) : Big (.fix b) s t :=
  BigK.fix_done h
theorem Big.fix_again {b : Stmt} {s u t : State} (h₁ : BigK b s u true)
    (h₂ : Big (.fix b) u t) : Big (.fix b) s t := BigK.fix_again h₁ h₂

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

/-- An operation does the same wherever it is, and moves on by one. -/
theorem exec_at (o' : Op) (s : State) (o : Nat)
    (h : (exec o'.instr s).status = .running) :
    exec o'.instr (s.at o) = (exec o'.instr s).at (o + 1) := by
  cases o' <;>
    simp only [Op.instr, exec, State.cells?, State.at, State.next, State.fault] at h ⊢ <;>
    (repeat' split) <;> simp_all

theorem BigK.running {c : Stmt} {s t : State} {k : Bool} (h : BigK c s t k)
    (hs : s.status = .running) : t.status = .running := by
  induction h with
  | skip => exact hs
  | op _ _ h => exact h
  | seq _ _ iha ihb => exact ihb (iha hs)
  | seq_again _ ih => exact ih hs
  | ite_eq_true _ _ _ _ ih => exact ih hs
  | @ite_eq_false _ _ _ _ _ _ _ _ k _ _ _ _ ih => cases k <;> simpa [past] using ih hs
  | @ite_ne_true _ _ _ _ _ _ _ _ k _ _ _ _ ih => cases k <;> simpa [past] using ih hs
  | ite_ne_false _ _ _ _ ih => exact ih hs
  | loop_eq_done h => exact h
  | loop_eq_step _ _ _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ hs)
  | loop_ne_done h => exact h
  | loop_ne_step _ _ _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ hs)
  | fix_done _ ih => exact ih hs
  | fix_again _ _ ih₁ ih₂ => exact ih₂ (ih₁ hs)
  | again _ h => exact h

theorem Big.running {c : Stmt} {s t : State} (h : Big c s t) (hs : s.status = .running) :
    t.status = .running := BigK.running h hs

private theorem step_jeq_eq {p : Program} {s : State} {o x y tgt : Nat} {m n : Int}
    (hc : p[o]? = some (.jeq x y tgt)) (hs : s.status = .running)
    (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m = n) :
    step p (s.at o) = (tick s 1).at tgt := by
  simp [step, hs, hc, exec, hx, hy, h, State.at, tick]

private theorem step_jeq_ne {p : Program} {s : State} {o x y tgt : Nat} {m n : Int}
    (hc : p[o]? = some (.jeq x y tgt)) (hs : s.status = .running)
    (hx : s.regs x = .num m) (hy : s.regs y = .num n) (h : m ≠ n) :
    step p (s.at o) = (tick s 1).at (o + 1) := by
  simp [step, hs, hc, exec, hx, hy, h, State.at, tick, State.next]

private theorem step_jmp {p : Program} {s : State} {o tgt : Nat}
    (hc : p[o]? = some (.jmp tgt)) (hs : s.status = .running) :
    step p (s.at o) = (tick s 1).at tgt := by
  simp [step, hs, hc, exec, State.at, tick]

/-- Where a run of `c` placed at `o` ends: at the end of `c`, or at the top of
the enclosing `fix` if it ended at `again`. -/
def Stmt.dest (c : Stmt) (k : Bool) (o top : Nat) : Nat := if k then top else o + c.size

/-- The machine code of `c` does what `BigK c` says, wherever it is placed. -/
theorem BigK.sound {c : Stmt} {s t : State} {k : Bool} (h : BigK c s t k) :
    ∀ (p : Program) (o top : Nat), CodeAt p o (c.compile o top) → s.status = .running →
      ∃ n, run p n (s.at o) = t.at (c.dest k o top) := by
  induction h with
  | skip s => intro p o top _ _; exact ⟨0, by simp [Stmt.dest, Stmt.size]⟩
  | op o' s hr =>
    intro p o top hc hs
    have hc' : p[o]? = some o'.instr := hc 0 (by simp [Stmt.compile])
    refine ⟨0 + 1, run_cons ?_ rfl⟩
    simp only [step, State.at_status, hs, State.at_pc, hc', Stmt.size, Stmt.dest]
    exact exec_at o' s o hr
  | @seq a b s u t k ha hb iha ihb =>
    intro p o top hc hs
    obtain ⟨hca, hcb⟩ := CodeAt.append hc
    rw [Stmt.length_compile] at hcb
    obtain ⟨n₁, h₁⟩ := iha p o top hca hs
    simp only [Stmt.dest, Bool.false_eq_true, ite_false] at h₁
    obtain ⟨n₂, h₂⟩ := ihb p (o + a.size) top hcb (ha.running hs)
    refine ⟨n₁ + n₂, run_app h₁ ?_⟩
    rw [h₂]
    cases k <;> simp [Stmt.dest, Stmt.size, Nat.add_assoc]
  | @seq_again a b s t ha iha =>
    intro p o top hc hs
    obtain ⟨hca, -⟩ := CodeAt.append hc
    obtain ⟨n₁, h₁⟩ := iha p o top hca hs
    exact ⟨n₁, by simpa [Stmt.dest] using h₁⟩
  | @ite_eq_true x y t e s r m n k hx hy hmn ht ih =>
    intro p o top hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨-, hc⟩ := CodeAt.append hc
    obtain ⟨-, hc⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hc
    obtain ⟨n₁, h₁⟩ := ih p (o + e.size + 2) top (hc.of_eq (by omega)) hs
    refine ⟨n₁ + 1, run_cons (step_jeq_eq hj hs hx hy hmn) ?_⟩
    rw [h₁]
    cases k <;> simp only [Stmt.dest, Stmt.size] <;> congr 1 <;> simp <;> omega
  | @ite_eq_false x y t e s r m n k hx hy hmn he ih =>
    intro p o top hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨hce, hc⟩ := CodeAt.append hc
    obtain ⟨hjmp, -⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hjmp
    obtain ⟨n₁, h₁⟩ := ih p (o + 1) top hce hs
    cases k with
    | true =>
      exact ⟨n₁ + 1, run_cons (step_jeq_ne hj hs hx hy hmn) (by simpa [Stmt.dest] using h₁)⟩
    | false =>
      refine ⟨(n₁ + (0 + 1)) + 1, run_cons (step_jeq_ne hj hs hx hy hmn)
        (run_app h₁ (run_cons (step_jmp hjmp (he.running hs)) ?_))⟩
      simp only [run_zero, Stmt.size, Stmt.dest, past_false]
      congr 1; simp; omega
  | @ite_ne_true x y t e s r m n k hx hy hmn ht ih =>
    intro p o top hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨hct, hc⟩ := CodeAt.append hc
    obtain ⟨hjmp, -⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hjmp
    obtain ⟨n₁, h₁⟩ := ih p (o + 1) top hct hs
    cases k with
    | true =>
      exact ⟨n₁ + 1, run_cons (step_jeq_ne hj hs hx hy hmn) (by simpa [Stmt.dest] using h₁)⟩
    | false =>
      refine ⟨(n₁ + (0 + 1)) + 1, run_cons (step_jeq_ne hj hs hx hy hmn)
        (run_app h₁ (run_cons (step_jmp hjmp (ht.running hs)) ?_))⟩
      simp only [run_zero, Stmt.size, Stmt.dest, past_false]
      congr 1; simp; omega
  | @ite_ne_false x y t e s r m n k hx hy hmn he ih =>
    intro p o top hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨-, hc⟩ := CodeAt.append hc
    obtain ⟨-, hc⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hc
    obtain ⟨n₁, h₁⟩ := ih p (o + t.size + 2) top (hc.of_eq (by omega)) hs
    refine ⟨n₁ + 1, run_cons (step_jeq_eq hj hs hx hy hmn) ?_⟩
    rw [h₁]
    cases k <;> simp only [Stmt.dest, Stmt.size] <;> congr 1 <;> simp <;> omega
  | @loop_eq_done x y b s m n hs0 hx hy hmn =>
    intro p o top hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨hjmp, -⟩ := CodeAt.cons hc
    refine ⟨(0 + 1) + 1, run_cons (step_jeq_ne hj hs hx hy hmn)
      (run_cons (step_jmp hjmp hs) ?_)⟩
    simp [tick, State.at, Stmt.size, Stmt.dest, Nat.add_assoc]
  | @loop_eq_step x y b s u t m n hx hy hmn hb hl ihb ihl =>
    intro p o top hc hs
    have hc0 := hc
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨-, hc⟩ := CodeAt.cons hc
    obtain ⟨hcb, hc⟩ := CodeAt.append hc
    obtain ⟨hjmp, -⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hjmp
    obtain ⟨n₁, h₁⟩ := ihb p (o + 2) top (hcb.of_eq (by omega)) hs
    have hu := hb.running hs
    obtain ⟨n₂, h₂⟩ := ihl p o top hc0 hu
    refine ⟨(n₁ + (n₂ + 1)) + 1, run_cons (step_jeq_eq hj hs hx hy hmn)
      (run_app h₁ (run_cons (step_jmp (by rw [← hjmp]; simp [Stmt.dest]) hu) h₂))⟩
  | @loop_ne_done x y b s m n hs0 hx hy hmn =>
    intro p o top hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨hj, -⟩ := CodeAt.cons hc
    exact ⟨0 + 1, run_cons (step_jeq_eq hj hs hx hy hmn)
      (by simp [Stmt.size, Stmt.dest, Nat.add_assoc])⟩
  | @loop_ne_step x y b s u t m n hx hy hmn hb hl ihb ihl =>
    intro p o top hc hs
    have hc0 := hc
    simp only [Stmt.compile] at hc
    obtain ⟨hj, hc⟩ := CodeAt.cons hc
    obtain ⟨hcb, hc⟩ := CodeAt.append hc
    obtain ⟨hjmp, -⟩ := CodeAt.cons hc
    rw [Stmt.length_compile] at hjmp
    obtain ⟨n₁, h₁⟩ := ihb p (o + 1) top hcb hs
    have hu := hb.running hs
    obtain ⟨n₂, h₂⟩ := ihl p o top hc0 hu
    exact ⟨(n₁ + (n₂ + 1)) + 1, run_cons (step_jeq_ne hj hs hx hy hmn)
      (run_app (by simpa [Stmt.dest] using h₁) (run_cons (step_jmp hjmp hu) h₂))⟩
  | @fix_done b s t hb ih =>
    intro p o top hc hs
    simp only [Stmt.compile] at hc
    obtain ⟨n₁, h₁⟩ := ih p o o hc hs
    exact ⟨n₁, by simpa [Stmt.dest, Stmt.size] using h₁⟩
  | @fix_again b s u t hb hf ihb ihf =>
    intro p o top hc hs
    have hc0 := hc
    simp only [Stmt.compile] at hc
    obtain ⟨n₁, h₁⟩ := ihb p o o hc hs
    obtain ⟨n₂, h₂⟩ := ihf p o top hc0 (hb.running hs)
    exact ⟨n₁ + n₂, run_app (by simpa [Stmt.dest] using h₁) h₂⟩
  | again s hs0 =>
    intro p o top hc hs
    have hj : p[o]? = some (.jmp top) := hc 0 (by simp [Stmt.compile])
    exact ⟨0 + 1, run_cons (step_jmp hj hs) (by simp [Stmt.dest])⟩

/-- The machine code of `c` does what `Big c` says, wherever it is placed. -/
theorem Big.sound {c : Stmt} {s t : State} (h : Big c s t) :
    ∀ (p : Program) (o top : Nat), CodeAt p o (c.compile o top) → s.status = .running →
      ∃ n, run p n (s.at o) = t.at (o + c.size) := by
  intro p o top hc hs
  simpa [Stmt.dest] using BigK.sound h p o top hc hs

/-- Running a whole program: if `Big c s t`, the program `c` then `halt` halts
from `s` with the data of `t`, having paid one more step for `halt`. -/
theorem program_run {c : Stmt} {s t : State} (h : Big c s t) (hpc : s.pc = 0)
    (hs : s.status = .running) :
    ∃ n, (run (program c) n s).status = .halted ∧
      (run (program c) n s).steps = t.steps + 1 ∧
      (run (program c) n s).regs = t.regs ∧ (run (program c) n s).heap = t.heap := by
  have hc : CodeAt (program c) 0 (c.compile 0 0) := by
    intro i hi
    simp only [Nat.zero_add, program]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  obtain ⟨n, hn⟩ := h.sound (program c) 0 0 hc hs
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

end BetterBound.Lang
