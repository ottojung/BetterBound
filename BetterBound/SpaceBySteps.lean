import BetterBound.Space
import BetterBound.Encoding

/-!
# A bound on memory from a bound on time

A program that makes no vector and converts nothing can only make its numbers
larger one step at a time. So after t steps no number is larger than t plus the
largest number it started from: the literals in the program and the lengths of
the input's vectors. Its extra memory is the digits of that sum, and a program
whose steps grow like a power of the input's size uses memory that grows only
like the number of digits of the size (`logMemory_of_steps`).

For such a program the bound on the steps is therefore all that a problem with a
memory limit asks for. This file uses only Lean's core library.
-/

namespace BetterBound

/-- An instruction that makes no vector, converts nothing, and holds no literal
above `M`. -/
def Instr.plain (M : Nat) : Instr → Bool
  | .const _ n => n ≤ M
  | .mkvec _ _ | .toNum _ _ | .toBits _ _ => false
  | _ => true

/-- Every number in a register is at most `M` plus the steps so far, no vector is
longer than `M`, and no memory has been used beyond the digits of such numbers. -/
structure Small (M : Nat) (s : State) : Prop where
  made : s.made = 0
  regs : ∀ r n, s.regs r = .num n → n.natAbs ≤ M + s.steps
  heap : ∀ cs ∈ s.heap, cs.length ≤ M
  wide : s.widest ≤ (toBits (M + s.steps)).length

theorem Small.put {M : Nat} {s : State} (h : Small M s) {c : Nat} (hc : 1 ≤ c) (r : Reg) (v : Val)
    (hv : ∀ n, v = .num n → n.natAbs ≤ M + s.steps + 1) : Small M ((s.next c).put r v) := by
  have hle : M + s.steps + 1 ≤ M + (s.steps + c) := by omega
  refine ⟨h.made, fun r' n hr => ?_, h.heap, ?_⟩
  · simp only [State.next, setReg] at hr ⊢
    split at hr
    · have := hv n hr; omega
    · have := h.regs r' n hr; omega
  · simp only [State.next, widen_le_iff]
    refine ⟨Nat.le_trans h.wide (toBits_length_mono (by omega)), ?_⟩
    cases v with
    | num n => exact Val.width_num_le (Nat.le_trans (hv n rfl) hle)
    | vec id => simp

theorem Small.fault {M : Nat} {s : State} (h : Small M s) : Small M s.fault := ⟨h.1, h.2, h.3, h.4⟩

theorem Small.jump {M : Nat} {s : State} (h : Small M s) (t : Nat) :
    Small M { s with pc := t, steps := s.steps + 1 } :=
  ⟨h.made, fun r n hr => by have := h.regs r n hr; simp only; omega, h.heap,
    Nat.le_trans h.wide (toBits_length_mono (by simp only; omega))⟩

theorem Small.exec {M : Nat} {s : State} (h : Small M s) (i : Instr) (hi : i.plain M = true) :
    Small M (exec i s) := by
  have cells : ∀ {v id cs}, s.cells? v = some (id, cs) → cs.length ≤ M := by
    intro v id cs hc
    unfold State.cells? at hc
    split at hc
    · next j _ =>
      cases hj : s.heap[j]? with
      | none => simp [hj] at hc
      | some ds =>
        simp only [hj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
        exact hc.2 ▸ h.heap ds (List.mem_of_getElem? hj)
    · cases hc
  cases i with
  | const d n =>
    simp only [Instr.plain, decide_eq_true_eq] at hi
    refine h.put (Nat.le_refl 1) d _ ?_
    rintro _ ⟨⟩; omega
  | inc r =>
    simp only [BetterBound.exec]; split
    · next n hr => exact h.put (Nat.le_refl 1) r _ (by rintro _ ⟨⟩; have := h.regs r n hr; omega)
    · exact h.fault
  | dec r =>
    simp only [BetterBound.exec]; split
    · next n hr => exact h.put (Nat.le_refl 1) r _ (by rintro _ ⟨⟩; have := h.regs r n hr; omega)
    · exact h.fault
  | copy d r =>
    exact h.put (Nat.le_refl 1) d _ (fun n hr => by have := h.regs r n hr; omega)
  | jmp t => exact h.jump t
  | jeq a b t =>
    simp only [BetterBound.exec]; split
    · split
      · exact h.jump t
      · exact h.jump (s.pc + 1)
    · exact h.fault
  | mkvec d l => simp [Instr.plain] at hi
  | read d v i =>
    simp only [BetterBound.exec]; repeat' split
    all_goals first
      | exact h.fault
      | exact h.put (Nat.le_refl 1) d _ (by rintro _ ⟨⟩; first | (simp; omega) | (split <;> simp <;> omega) | simp)
  | write v i b =>
    simp only [BetterBound.exec]; repeat' split
    · next id cs k x hc _ _ _ =>
      have hn := h.jump (s.pc + 1)
      refine ⟨hn.made, hn.regs, fun ds hd => ?_, hn.wide⟩
      rcases List.mem_or_eq_of_mem_set hd with hd | rfl
      · exact h.heap ds hd
      · simpa using cells hc
    all_goals exact h.fault
  | len d v =>
    simp only [BetterBound.exec]; split
    · next id cs hc =>
      exact h.put (Nat.le_refl 1) d _ (by rintro _ ⟨⟩; have := cells hc; omega)
    · exact h.fault
  | toNum d v => simp [Instr.plain] at hi
  | toBits d r => simp [Instr.plain] at hi
  | halt => have := h.jump s.pc; exact ⟨this.1, this.2, this.3, this.4⟩

theorem Small.run {M : Nat} {p : Program} (hp : p.all (Instr.plain M) = true) :
    ∀ (n : Nat) {s : State}, Small M s → Small M (run p n s)
  | 0, _, h => h
  | n + 1, s, h => by
    refine Small.run hp n ?_
    unfold step
    split
    · split
      · next i hi => exact h.exec i (List.all_eq_true.mp hp i (List.mem_of_getElem? hi))
      · exact h.fault
    · exact h

/-- A fresh state with one vector of at most `M` cells and otherwise zeros. -/
theorem Small.init {M : Nat} {x : List Bool} (hx : x.length ≤ M) :
    Small M (State.init (fun r => if r = 0 then .vec 0 else .num 0) [x]) := by
  refine ⟨rfl, fun r n hr => ?_, by simpa [State.init] using hx, by simp [State.init]⟩
  simp only [State.init] at hr
  split at hr
  · cases hr
  · cases hr; simp

/-- A number that is at most a constant times a power of n + 1 has at most a
constant times as many digits as n, plus one. -/
theorem digits_of_power {N K c d n : Nat} (hK : K ≤ 2 ^ c) (h : N < K * (n + 1) ^ d) :
    (toBits N).length ≤ (c + d) * digitsPlusOne n := by
  have h1 : n + 1 ≤ 2 ^ (toBits n).length := lt_two_pow_toBits_length n
  have h2 : N < 2 ^ (c + (toBits n).length * d) := by
    refine Nat.lt_of_lt_of_le h ?_
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_le_mul hK (Nat.pow_le_pow_left h1 d)
  refine Nat.le_trans (toBits_length_le_iff.mpr h2) ?_
  unfold digitsPlusOne
  rw [Nat.mul_succ, Nat.add_mul, Nat.mul_comm (toBits n).length d]
  omega

/-- A program that makes no vector and converts nothing meets a logarithmic
memory limit if its steps, together with the length of its row and its literals,
stay below a constant times a power of the input's size plus one. -/
theorem logMemory_of_steps {α : Type} {p : Program} {row : α → List Bool} {size : α → Nat}
    (L K c d : Nat) (hp : p.all (Instr.plain L) = true) (hK : K ≤ 2 ^ c)
    (h : ∀ x, ∃ f, (run p f (State.init (fun r => if r = 0 then .vec 0 else .num 0) [row x])).status
        = .halted ∧
      L + (row x).length +
        (run p f (State.init (fun r => if r = 0 then .vec 0 else .num 0) [row x])).steps
        < K * (size x + 1) ^ d) :
    LogMemory p (fun x => State.init (fun r => if r = 0 then .vec 0 else .num 0) [row x]) size := by
  refine ⟨c + d, fun x => ?_⟩
  obtain ⟨f, hf, hs⟩ := h x
  refine memoryWithin_of_halted hf ?_
  have hp' : p.all (Instr.plain (L + (row x).length)) = true := by
    rw [List.all_eq_true] at hp ⊢
    intro i hi
    have := hp i hi
    cases i <;> simp_all [Instr.plain] <;> omega
  have hs' := Small.run hp' f (Small.init (x := row x) (by omega))
  unfold State.memory
  rw [hs'.made, Nat.zero_add]
  exact Nat.le_trans hs'.wide (digits_of_power hK hs)

end BetterBound
