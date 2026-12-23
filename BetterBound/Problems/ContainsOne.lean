import BetterBound.Distributions

/-!
# Problem `contains-one`: does a bit string contain a 1?

A toy problem that exercises the whole pipeline.

* **Input:** a bit string, placed in a vector referred to by register 0. Every
  other register holds 0.
* **Correct answer:** the machine halts with register 0 holding the number 1 if
  some bit is 1, and 0 otherwise.
* **Distribution:** D₁ from the conformance cases. A string of length n has
  probability 1/2^(2n+1).
* **Size cap:** 10,240 bytes.
* **Reference program:** scans the cells one by one. It takes at most
  `5n + 6` steps on a string of length n, so its score is at most 11, which is
  the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.ContainsOne

open BetterBound

/-- Register 0 refers to vector 0, the input; every other register holds 0. -/
def initRegs : Reg → Val := fun r => if r = 0 then .vec 0 else .num 0

/-- The machine state at the start of a run on input `x`. -/
def init (x : List Bool) : State := State.init initRegs [x]

/-- The right answer: 1 if some bit is 1, and 0 otherwise. -/
def answer (x : List Bool) : Nat := if true ∈ x then 1 else 0

/-- A final state is correct if register 0 holds the right answer. -/
def Correct (x : List Bool) (s : State) : Prop := s.regs 0 = .num (answer x)

/-- The problem, version 1. -/
noncomputable def problem : Problem where
  Input := List Bool
  init := init
  Correct := Correct
  dist := BitStrings.d1
  sizeCap := 10240

@[simp] theorem problem_init (x : List Bool) : problem.init x = init x := rfl
@[simp] theorem problem_Correct (x : List Bool) (s : State) :
    problem.Correct x s = Correct x s := rfl
@[simp] theorem problem_dist : problem.dist = BitStrings.d1 := rfl
@[simp] theorem problem_sizeCap : problem.sizeCap = 10240 := rfl

/-- If every run halts correctly within `a * n + b` steps on strings of length
n, the program is correct and its score is at most `a + b`. This is the usual way
to certify a program for this problem. -/
theorem certify_of_linear (p : Program) (a b : ℕ)
    (hsize : p.byteSize ≤ 10240)
    (h : ∀ x : List Bool, ∃ f, (run p f (init x)).status = .halted ∧
      (run p f (init x)).steps ≤ a * x.length + b ∧ Correct x (run p f (init x))) :
    Certified problem p (a + b) 1 where
  size := hsize
  correct := by
    intro x
    obtain ⟨f, hh, -, hc⟩ := h x
    exact ⟨_, final_eq hh, hc⟩
  score := by
    rw [Nat.cast_one, div_one, Nat.cast_add]
    refine le_trans (Problem.score_le_of_time_le problem p
      (fun x => (a : ℝ≥0∞) * (x : List Bool).length + b) ?_) ?_
    · intro x
      obtain ⟨f, hh, hs, -⟩ := h x
      have ht : time p (problem.init x) = (run p f (init x)).steps := time_eq hh
      rw [ht]
      exact_mod_cast hs
    · exact BitStrings.expect_linear_le _ a b (fun _ => le_rfl)

/-! ## The reference program -/

/-- Scan the cells from the first; answer 1 at the first 1, or 0 at the end.
Registers: 1 holds the length, 2 the position, 3 the bit read, 4 the number 1. -/
def reference : Program := [
  .len 1 0,        -- 0: r1 := length
  .const 2 0,      -- 1: r2 := 0
  .const 4 1,      -- 2: r4 := 1
  .jeq 2 1 8,      -- 3: at the end, answer 0
  .read 3 0 2,     -- 4: r3 := cell r2
  .jeq 3 4 10,     -- 5: a 1, answer 1
  .inc 2,          -- 6: next cell
  .jmp 3,          -- 7
  .const 0 0,      -- 8
  .halt,           -- 9
  .const 0 1,      -- 10
  .halt            -- 11
]

/-- What holds at the top of the loop, at position `i`, after `c` steps. -/
structure AtLoop (x : List Bool) (i c : Nat) (s : State) : Prop where
  pc : s.pc = 3
  heap : s.heap = [x]
  steps : s.steps = c
  status : s.status = .running
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num x.length
  r2 : s.regs 2 = .num i
  r4 : s.regs 4 = .num 1

theorem run_setup (x : List Bool) : AtLoop x 0 3 (run reference 3 (init x)) := by
  constructor <;>
    simp [run, step, reference, exec, init, State.init, initRegs, State.cells?, State.next, setReg]

theorem run_iter (x : List Bool) (i c : Nat) (s : State) (h : AtLoop x i c s)
    (hi : i < x.length) (hb : x[i]? = some false) :
    AtLoop x (i + 1) (c + 5) (run reference 5 s) := by
  obtain ⟨hpc, hheap, hsteps, hst, h0, h1, h2, h4⟩ := h
  have hne : i ≠ x.length := Nat.ne_of_lt hi
  constructor <;>
    simp [run, step, reference, exec, State.cells?, State.next, setReg, State.fault,
      hpc, hheap, hsteps, hst, h0, h1, h2, h4, hne, hb] <;> omega

theorem run_found (x : List Bool) (i c : Nat) (s : State) (h : AtLoop x i c s)
    (hi : i < x.length) (hb : x[i]? = some true) :
    (run reference 5 s).status = .halted ∧ (run reference 5 s).steps = c + 5 ∧
    (run reference 5 s).regs 0 = .num 1 := by
  obtain ⟨hpc, hheap, hsteps, hst, h0, h1, h2, h4⟩ := h
  have hne : i ≠ x.length := Nat.ne_of_lt hi
  simp [run, step, reference, exec, State.cells?, State.next, setReg, State.fault,
    hpc, hheap, hsteps, hst, h0, h1, h2, h4, hne, hb] <;> omega

theorem run_done (x : List Bool) (c : Nat) (s : State) (h : AtLoop x x.length c s) :
    (run reference 3 s).status = .halted ∧ (run reference 3 s).steps = c + 3 ∧
    (run reference 3 s).regs 0 = .num 0 := by
  obtain ⟨hpc, hheap, hsteps, hst, h0, h1, h2, h4⟩ := h
  simp [run, step, reference, exec, State.cells?, State.next, setReg, State.fault,
    hpc, hheap, hsteps, hst, h0, h1, h2, h4] <;> omega

theorem loop_spec (x : List Bool) : ∀ k i c s, AtLoop x i c s → i + k = x.length →
    (∀ j, j < i → x[j]? = some false) →
    ∃ f, (run reference f s).status = .halted ∧
      (run reference f s).steps ≤ c + 5 * k + 3 ∧ Correct x (run reference f s) := by
  intro k
  induction k with
  | zero =>
    intro i c s hs hik hpre
    have hi : i = x.length := by omega
    subst hi
    obtain ⟨h1, h2, h3⟩ := run_done x c s hs
    refine ⟨3, h1, by omega, ?_⟩
    have hno : true ∉ x := by
      intro hm
      obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hm
      have := hpre j hj
      rw [List.getElem?_eq_getElem hj, hxj] at this
      simp at this
    simp [Correct, answer, hno, h3]
  | succ k ih =>
    intro i c s hs hik hpre
    have hi : i < x.length := by omega
    cases hb : x[i] with
    | true =>
      have hb' : x[i]? = some true := by rw [List.getElem?_eq_getElem hi, hb]
      obtain ⟨h1, h2, h3⟩ := run_found x i c s hs hi hb'
      refine ⟨5, h1, by omega, ?_⟩
      have hm : true ∈ x := by rw [← hb]; exact List.getElem_mem hi
      simp [Correct, answer, hm, h3]
    | false =>
      have hb' : x[i]? = some false := by rw [List.getElem?_eq_getElem hi, hb]
      obtain ⟨f, h1, h2, h3⟩ := ih (i + 1) (c + 5) _ (run_iter x i c s hs hi hb') (by omega)
        (by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hpre j hj
          · exact hb')
      refine ⟨5 + f, ?_, ?_, ?_⟩ <;> rw [run_add]
      · exact h1
      · omega
      · exact h3

theorem reference_spec (x : List Bool) :
    ∃ f, (run reference f (init x)).status = .halted ∧
      (run reference f (init x)).steps ≤ 5 * x.length + 6 ∧
      Correct x (run reference f (init x)) := by
  obtain ⟨f, h1, h2, h3⟩ :=
    loop_spec x x.length 0 3 _ (run_setup x) (by omega) (by intro j hj; omega)
  refine ⟨3 + f, ?_, ?_, ?_⟩ <;> rw [run_add]
  · exact h1
  · omega
  · exact h3

/-- The reference program's certificate: its score is at most 11 = B₀. -/
theorem reference_certified : Certified problem reference 11 1 :=
  certify_of_linear reference 5 6 (by decide) reference_spec

end BetterBound.Problems.ContainsOne
