import BetterBound.Runs

/-!
# Memory limits

Some problems ask for more than right answers: they also limit how much memory a
program may use while it runs. This file is the shared library for such limits.
A problem states one through `Problem.Behaves` (in `BetterBound.Semantics`), and
a certificate proves it.

* **What counts.** A run's extra memory at a state, `State.memory`, is the
  number of cells of the vectors it has made, plus one for each such vector
  (`State.made`), plus the most binary digits of any number it has put in a
  register (`State.widest`). The input's own vectors and numbers do not count,
  so a program may write to its input vectors for free. Vectors are never
  freed, so every vector a program makes counts until the run ends. A program
  uses a fixed number of registers, so counting only the widest number, rather
  than adding up all of them, changes the total by at most a constant factor.
* **A limit.** `MemoryWithin p s b`: every state of the run of `p` from `s` has
  extra memory at most `b`. Both counts only grow, so it is enough to bound the
  state where the run halts (`memoryWithin_of_halted`). A proof about a program
  therefore bounds memory the same way it bounds steps: through the final
  state, with the same rules for each form of the language.
* **A rate of growth.** `MemoryGrowth C p init size g`: on every input `x`, the
  run uses at most `C * g (size x)`. `LogMemory` is the case where `g` is the
  number of binary digits, plus one: memory may grow only as fast as the number
  of digits in the input's size. The problem names the constant `C`. If the
  program could choose it, a large enough one would cover any use of memory on
  every input up to a fixed size, and so on every likely input.

Packing the input into one number is not a way around a limit: the number's
digits count (see `BetterBoundTests/Space.lean`).
-/

namespace BetterBound

/-! ## Binary digits -/

theorem toBitsAux_length_le_iff : ∀ (f n b : Nat), n ≤ f →
    ((toBitsAux f n).length ≤ b ↔ n < 2 ^ b)
  | 0, n, b, h => by
    have : n = 0 := by omega
    subst this
    simp [toBitsAux, Nat.two_pow_pos]
  | f + 1, n, b, h => by
    by_cases hn : n = 0
    · subst hn; simp [toBitsAux, Nat.two_pow_pos]
    · have ih := toBitsAux_length_le_iff f (n / 2)
      simp only [toBitsAux, hn, if_false, List.length_cons]
      cases b with
      | zero => simp; omega
      | succ b =>
        rw [Nat.add_le_add_iff_right, ih b (by omega), Nat.pow_succ]
        constructor
        · intro h'; omega
        · intro h'; omega

/-- The binary digits of `n` fit in `b` digits exactly when `n < 2 ^ b`. -/
theorem toBits_length_le_iff {n b : Nat} : (toBits n).length ≤ b ↔ n < 2 ^ b :=
  toBitsAux_length_le_iff n n b (Nat.le_refl n)

theorem lt_two_pow_toBits_length (n : Nat) : n < 2 ^ (toBits n).length :=
  toBits_length_le_iff.mp (Nat.le_refl _)

/-- A smaller number has no more digits. -/
theorem toBits_length_mono {m n : Nat} (h : m ≤ n) : (toBits m).length ≤ (toBits n).length :=
  toBits_length_le_iff.mpr (Nat.lt_of_le_of_lt h (lt_two_pow_toBits_length n))

/-! ## The width of a register's value -/

theorem Val.width_num (n : Int) : (Val.num n).width = (toBits n.natAbs).length := by
  unfold Val.width; rfl

@[simp] theorem Val.width_vec (id : Nat) : (Val.vec id).width = 0 := by
  unfold Val.width; rfl

/-- The width of a number of absolute value at most `M` is at most the number of
digits of `M`. This is the usual way to bound a program's numbers. -/
theorem Val.width_num_le {n : Int} {M : Nat} (h : n.natAbs ≤ M) :
    (Val.num n).width ≤ (toBits M).length := by
  rw [Val.width_num]; exact toBits_length_mono h

theorem widen_eq (w : Nat) (v : Val) : widen w v = max w v.width := by unfold widen; rfl

@[simp] theorem widen_le_iff {w b : Nat} {v : Val} : widen w v ≤ b ↔ w ≤ b ∧ v.width ≤ b := by
  rw [widen_eq]; exact Nat.max_le

theorem le_widen (w : Nat) (v : Val) : w ≤ widen w v := by rw [widen_eq]; exact Nat.le_max_left _ _

/-! ## Memory only grows -/

/-- The extra memory a state has used: see the top of this file. -/
def State.memory (s : State) : Nat := s.made + s.widest

theorem exec_grows (i : Instr) (s : State) :
    s.made ≤ (exec i s).made ∧ s.widest ≤ (exec i s).widest := by
  cases i <;> simp only [exec, State.next, State.fault, State.put] <;> (repeat' split) <;>
    simp [le_widen] <;> omega

theorem step_grows (p : Program) (s : State) :
    s.made ≤ (step p s).made ∧ s.widest ≤ (step p s).widest := by
  unfold step
  split
  · split
    · exact exec_grows _ _
    · simp [State.fault]
  · simp

theorem memory_le_run (p : Program) : ∀ (k : Nat) (u : State), u.memory ≤ (run p k u).memory
  | 0, _ => Nat.le_refl _
  | k + 1, u => by
    rw [run_succ]
    have := step_grows p u
    exact Nat.le_trans (by unfold State.memory; omega) (memory_le_run p k (step p u))

theorem run_grows (p : Program) {m n : Nat} (s : State) (h : m ≤ n) :
    (run p m s).memory ≤ (run p n s).memory := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [run_add]
  exact memory_le_run p k _

/-! ## Limits -/

/-- Every state of the run of `p` from `s` uses at most `b` of extra memory. -/
def MemoryWithin (p : Program) (s : State) (b : Nat) : Prop := ∀ n, (run p n s).memory ≤ b

/-- A run that halts within the limit stays within it all along, because memory
only grows. -/
theorem memoryWithin_of_halted {p : Program} {s : State} {n b : Nat}
    (h : (run p n s).status = .halted) (hb : (run p n s).memory ≤ b) : MemoryWithin p s b := by
  intro k
  by_cases hk : k ≤ n
  · exact Nat.le_trans (run_grows p s hk) hb
  · rw [run_stable p h (by omega)]; exact hb

/-- Memory that grows at most like `g` of the input's size, with one constant `C`
for every input `x`. -/
def MemoryGrowth (C : Nat) {α : Type} (p : Program) (init : α → State) (size : α → Nat) (g : Nat → Nat) :
    Prop :=
  ∀ x, MemoryWithin p (init x) (C * g (size x))

/-- The number of binary digits of `n`, plus one. It is 1 for 0, so a
logarithmic limit still allows a fixed amount of memory on the smallest inputs. -/
def digitsPlusOne (n : Nat) : Nat := (toBits n).length + 1

/-- Memory may grow only as fast as the number of digits in the input's size. -/
abbrev LogMemory (C : Nat) {α : Type} (p : Program) (init : α → State) (size : α → Nat) : Prop :=
  MemoryGrowth C p init size digitsPlusOne

end BetterBound
