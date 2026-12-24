import BetterBound.Scheme

/-!
# The reference program for `contains-one-v2`

It scans the bits from the first, and stops at the first 1. This file uses only
Lean's core library.

The proofs name registers by number, in the order of `scheme_variables`: 0
`bits`, the input; 1 `n`, its length; 2 `pos`, the position; 3 `bit`, the bit
read; 4 `one`; 5 `answer`.
-/

namespace BetterBound.Problems.ContainsOne

open BetterBound BetterBound.Lang

set_option linter.unusedSimpArgs false

/-! ## The problem's input and answer -/

/-- Register 0 refers to vector 0, the input; every other register holds 0. -/
def initRegs : Reg → Val := fun r => if r = 0 then .vec 0 else .num 0

/-- The machine state at the start of a run on input `x`. -/
def init (x : List Bool) : State := State.init initRegs [x]

/-- The right answer: 1 if some bit is 1, and 0 otherwise. -/
def answer (x : List Bool) : Nat := if true ∈ x then 1 else 0

/-- A final state is correct if register 0 holds the right answer. -/
def Correct (x : List Bool) (s : State) : Prop := s.regs 0 = .num (answer x)

/-! ## The program -/

scheme_variables bits n pos bit one result

/-- Look at one bit: at a 1, note the answer and jump to the end; at a 0, move
on. -/
def scanBit : Stmt := [scheme| (begin
  (set! bit (vector-ref bits pos))
  (if (= bit one)
      (begin (set! result 1) (set! pos n))
      (set! pos (+ pos 1)))) ]

/-- The reference program. -/
def reference : Scheme := [scheme|
  (define (containsOne bits)
    (set! n (vector-length bits))
    (set! one 1)
    (while (not (= pos n))
      (scanBit))
    result) ]

/-! ## Its proof -/

/-- What holds at the top of the loop, at position `i`, with answer `a`. -/
structure AtLoop (x : List Bool) (i a : Nat) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = [x]
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num x.length
  r2 : s.regs 2 = .num i
  r4 : s.regs 4 = .num 1
  r5 : s.regs 5 = .num a

/-- The loop of the program. -/
def scan : Stmt := .loop (.ne 2 1) scanBit

theorem scan_zero {x : List Bool} {i : Nat} {s : State} (h : AtLoop x i 0 s)
    (_hi : i < x.length) (hb : x[i]? = some false) :
    ∃ u, Big scanBit (tick s 1) u ∧ AtLoop x (i + 1) 0 u ∧ u.steps = s.steps + 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hr : (exec (Op.read 3 0 2).instr (tick s 1)).regs 3 = .num 0 := by
    simp [exec, State.cells?, State.next, setReg, h2, h3, h5, hb]
  have hone : (exec (Op.read 3 0 2).instr (tick s 1)).regs 4 = .num 1 := by
    simp [exec, State.cells?, State.next, setReg, h2, h3, h5, h6, hb]
  refine ⟨_, Big.block_cons (Big.op _ _ ?_) (Big.ite_eq_false hr hone (by decide)
    (Big.op _ _ ?_)), ?_, ?_⟩
  · simp [exec, State.cells?, State.next, h1, h2, h3, h5, hb]
  · simp [exec, State.cells?, State.next, setReg, h1, h2, h3, h5, hb]
  · constructor <;> simp [exec, State.cells?, State.next, setReg, h1, h2, h3, h4, h5, h6, h7, hb]
  · simp [exec, State.cells?, State.next, setReg, h2, h3, h5, hb] <;> omega

theorem scan_one {x : List Bool} {i : Nat} {s : State} (h : AtLoop x i 0 s)
    (_hi : i < x.length) (hb : x[i]? = some true) :
    ∃ u, Big scanBit (tick s 1) u ∧ AtLoop x x.length 1 u ∧ u.steps = s.steps + 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hr : (exec (Op.read 3 0 2).instr (tick s 1)).regs 3 = .num 1 := by
    simp [exec, State.cells?, State.next, setReg, h2, h3, h5, hb]
  have hone : (exec (Op.read 3 0 2).instr (tick s 1)).regs 4 = .num 1 := by
    simp [exec, State.cells?, State.next, setReg, h2, h3, h5, h6, hb]
  refine ⟨_, Big.block_cons (Big.op _ _ ?_) (Big.ite_eq_true hr hone rfl
    (Big.block_cons (Big.op _ _ ?_) (Big.op _ _ ?_))), ?_, ?_⟩
  · simp [exec, State.cells?, State.next, h1, h2, h3, h5, hb]
  · simp [exec, State.cells?, State.next, setReg, h1, h2, h3, h5, hb]
  · simp [exec, State.cells?, State.next, setReg, h1, h2, h3, h5, hb]
  · constructor <;> simp [exec, State.cells?, State.next, setReg, h1, h2, h3, h4, h5, h6, h7, hb]
  · simp [exec, State.cells?, State.next, setReg, h2, h3, h5, hb] <;> omega

theorem scan_spec (x : List Bool) : ∀ k i s, AtLoop x i 0 s → i + k = x.length →
    (∀ j, j < i → x[j]? = some false) →
    ∃ t, Big scan s t ∧ t.status = .running ∧ t.regs 5 = .num (answer x) ∧
      t.steps ≤ s.steps + 6 * k + 1 := by
  intro k
  induction k with
  | zero =>
    intro i s hs hik hpre
    have hi : i = x.length := by omega
    subst hi
    have hno : true ∉ x := by
      intro hm
      obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hm
      have := hpre j hj
      rw [List.getElem?_eq_getElem hj, hxj] at this
      simp at this
    refine ⟨tick s 1, Big.loop_ne_done hs.status hs.r2 hs.r1 rfl, by simp [hs.status],
      by simp [hs.r5, answer, hno], by simp⟩
  | succ k ih =>
    intro i s hs hik hpre
    have hi : i < x.length := by omega
    cases hb : x[i] with
    | true =>
      have hb' : x[i]? = some true := by rw [List.getElem?_eq_getElem hi, hb]
      obtain ⟨u, hu, hu1, hus⟩ := scan_one hs hi hb'
      have hm : true ∈ x := by rw [← hb]; exact List.getElem_mem hi
      refine ⟨tick (tick u 1) 1, Big.loop_ne_step hs.r2 hs.r1 (by omega) hu
        (Big.loop_ne_done (by simp [hu1.status]) (by simpa using hu1.r2)
          (by simpa using hu1.r1) rfl), by simp [hu1.status], by simp [hu1.r5, answer, hm], ?_⟩
      simp [hus]; omega
    | false =>
      have hb' : x[i]? = some false := by rw [List.getElem?_eq_getElem hi, hb]
      obtain ⟨u, hu, hu1, hus⟩ := scan_zero hs hi hb'
      have hu2 : AtLoop x (i + 1) 0 (tick u 1) :=
        ⟨by simp [hu1.status], hu1.heap, hu1.r0, hu1.r1, hu1.r2, hu1.r4, hu1.r5⟩
      obtain ⟨t, ht, ht1, ht2, hts⟩ := ih (i + 1) (tick u 1) hu2 (by omega)
        (by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hpre j hj
          · exact hb')
      refine ⟨t, Big.loop_ne_step hs.r2 hs.r1 (by omega) hu ht, ht1, ht2, ?_⟩
      simp at hts; omega

/-- The reference program answers every string of length n in at most `6n + 5`
steps. -/
theorem reference_spec (x : List Bool) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 6 * x.length + 5 ∧
      Correct x (run reference.code f (init x)) := by
  have hs0 : AtLoop x 0 0 (exec (Op.const 4 1).instr (exec (Op.len 1 0).instr (init x))) := by
    constructor <;> simp [exec, init, State.init, initRegs, State.cells?, State.next, setReg]
  obtain ⟨t, ht, ht1, ht2, hts⟩ := scan_spec x x.length 0 _ hs0 (by omega) (by intro j hj; omega)
  have hb : Big reference.main (init x) (exec (Op.copy 0 5).instr t) := by
    refine Big.seq (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_) ht))
      (Big.op _ _ ?_)
    · simp [exec, init, State.init, initRegs, State.cells?, State.next]
    · simp [exec, init, State.init, initRegs, State.cells?, State.next]
    · simp [exec, State.next, ht1]
  obtain ⟨f, hf, hfs, hfr, -⟩ := Scheme.run hb rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    have : (exec (Op.copy 0 5).instr t).steps = t.steps + 1 := by simp [exec, State.next]
    have h0 : (exec (Op.len 1 0).instr (init x)).steps = 1 := by
      simp [exec, init, State.init, initRegs, State.cells?, State.next]
    have h1 : (exec (Op.const 4 1).instr (exec (Op.len 1 0).instr (init x))).steps = 2 := by
      simp [exec, init, State.init, initRegs, State.cells?, State.next]
    omega
  · simp [Correct, hfr, exec, State.next, setReg, ht2]

end BetterBound.Problems.ContainsOne
