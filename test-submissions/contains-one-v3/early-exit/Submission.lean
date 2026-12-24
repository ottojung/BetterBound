import BetterBound.Problems.ContainsOne

/-! A program for `contains-one-v3` that leaves its loop as soon as it finds a 1:
`scan` calls itself only when the bit is 0, and when the bit is 1 it sets the
answer and simply ends. A bit costs 5 steps, one less than in the reference
program, which has to set `pos` to `n` to leave its loop. A string of length n
costs at most `5 + 5n + 1 + 1 + 1 = 5n + 8` steps, so the score is at most
`5·1 + 8 = 13`. -/

open BetterBound BetterBound.Lang BetterBound.Scheme BetterBound.Problems.ContainsOne

set_option linter.unusedSimpArgs false
-- Every rewriting step names its rules (`simp only`), because Mathlib, which
-- this file imports through the problem, adds rules of its own.

namespace BetterBoundSubmission

def program : Scheme.Program := scheme! "
(define (contains-one bits)
  (define n (vector-length bits))
  (define pos 0)
  (define bit 0)
  (define one 1)
  (define result 0)
  (define (scan)
    (if (not (= pos n))
        (begin
          (set! bit (vector-ref bits pos))
          (if (= bit one)
              (set! result 1)
              (begin
                (set! pos (+ pos 1))
                (scan))))))
  (scan)
  result)"

/-- What `scan` translates to: one look at a bit, where the call of itself
becomes `again`. Registers: 0 `bits`, 1 `n`, 2 `pos`, 3 `bit`, 4 `one`,
5 `result`. -/
def scanBody : Stmt :=
  .ite (.ne 2 1)
    (.seq (.op (.read 3 0 2)) (.ite (.eq 3 4) (.op (.const 5 1)) (.seq (.op (.inc 2)) .again)))
    .skip

theorem program_main : program.main =
    .seq (Stmt.block [.op (.len 1 0), .op (.const 2 0), .op (.const 3 0), .op (.const 4 1),
      .op (.const 5 0), .fix scanBody]) (.op (.copy 0 5)) := by decide +kernel

theorem body_zero {x : List Bool} {i : Nat} {s : State} (h : AtLoop x i 0 s)
    (hi : i < x.length) (hb : x[i]? = some false) :
    ∃ u, BigK scanBody s u true ∧ AtLoop x (i + 1) 0 u ∧ u.steps = s.steps + 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hne : (i : Int) ≠ (x.length : Int) := by omega
  have hr : (exec (Op.read 3 0 2).instr (tick s 1)).regs 3 = .num 0 := by
    simp only [exec, Op.instr, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, State.next, tick_steps, tick_status, Bool.false_eq_true, setReg]
  have hone : (exec (Op.read 3 0 2).instr (tick s 1)).regs 4 = .num 1 := by
    simp only [exec, Op.instr, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, State.next, tick_steps, tick_status, Bool.false_eq_true, setReg, Nat.succ_ne_self, h6]
  refine ⟨_, BigK.ite_ne_true h5 h4 hne (BigK.seq (BigK.op _ _ ?_)
    (BigK.ite_eq_false hr hone (by decide) (BigK.seq (BigK.op _ _ ?_) (BigK.again _ ?_)))),
    ?_, ?_⟩
  · simp only [exec, Op.instr, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, State.next, tick_steps, tick_status, h1, Bool.false_eq_true]
  · simp only [exec, Op.instr, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, State.next, tick_steps, tick_status, h1, Bool.false_eq_true, setReg, Nat.reduceEqDiff]
  · simp only [exec, Op.instr, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, State.next, tick_steps, tick_status, h1, Bool.false_eq_true, setReg, Nat.reduceEqDiff]
  · constructor <;> simp only [exec, Op.instr, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, State.next, tick_steps, tick_status, h1, Bool.false_eq_true, setReg, Nat.reduceEqDiff, past_true, reduceCtorEq, h4, Int.natCast_add, Int.cast_ofNat_Int, Nat.succ_ne_self, h6, h7]
  · simp only [exec, Op.instr, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, State.next, tick_steps, tick_status, Bool.false_eq_true, setReg, Nat.reduceEqDiff, past_true, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff] <;> omega

theorem body_one {x : List Bool} {i : Nat} {s : State} (h : AtLoop x i 0 s)
    (hi : i < x.length) (hb : x[i]? = some true) :
    ∃ u, Big scanBody s u ∧ u.status = .running ∧ u.regs 5 = .num 1 ∧
      u.steps = s.steps + 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hne : (i : Int) ≠ (x.length : Int) := by omega
  have hr : (exec (Op.read 3 0 2).instr (tick s 1)).regs 3 = .num 1 := by
    simp only [exec, Op.instr, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, State.next, tick_steps, tick_status, setReg]
  have hone : (exec (Op.read 3 0 2).instr (tick s 1)).regs 4 = .num 1 := by
    simp only [exec, Op.instr, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, State.next, tick_steps, tick_status, setReg, Nat.succ_ne_self, h6]
  refine ⟨_, BigK.ite_ne_true h5 h4 hne (BigK.seq (BigK.op _ _ ?_)
    (BigK.ite_eq_true hr hone rfl (BigK.op _ _ ?_))), ?_, ?_, ?_⟩
  · simp only [exec, Op.instr, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, State.next, tick_steps, tick_status, h1]
  · simp only [exec, Op.instr, State.next, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, tick_steps, tick_status, h1, Int.cast_ofNat_Int]
  · simp only [exec, Op.instr, State.next, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, tick_steps, tick_status, h1, Int.cast_ofNat_Int, past_false]
  · simp only [exec, Op.instr, State.next, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, tick_steps, tick_status, Int.cast_ofNat_Int, past_false, setReg]
  · simp only [exec, Op.instr, State.next, State.cells?, tick_regs, h3, tick_heap, h2, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, h5, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hb, tick_steps, tick_status, Int.cast_ofNat_Int, past_false, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff] <;> omega

theorem scan_spec (x : List Bool) : ∀ k i s, AtLoop x i 0 s → i + k = x.length →
    (∀ j, j < i → x[j]? = some false) →
    ∃ t, Big (.fix scanBody) s t ∧ t.status = .running ∧ t.regs 5 = .num (answer x) ∧
      t.steps ≤ s.steps + 5 * k + 1 := by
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
      simp only [Option.some.injEq, Bool.true_eq_false] at this
    refine ⟨tick s 1, Big.fix_done (Big.ite_ne_false hs.r2 hs.r1 rfl (Big.skip _)),
      by simp only [tick_status, hs.status], by simp only [tick_regs, hs.r5, Int.cast_ofNat_Int, answer, hno, ↓reduceIte], by simp only [tick_steps, Nat.mul_zero, Nat.add_zero, Std.le_refl]⟩
  | succ k ih =>
    intro i s hs hik hpre
    have hi : i < x.length := by omega
    cases hb : x[i] with
    | true =>
      have hb' : x[i]? = some true := by rw [List.getElem?_eq_getElem hi, hb]
      obtain ⟨u, hu, hu1, hu5, hus⟩ := body_one hs hi hb'
      have hm : true ∈ x := by rw [← hb]; exact List.getElem_mem hi
      exact ⟨u, Big.fix_done hu, hu1, by simp only [hu5, answer, hm, ↓reduceIte, Int.cast_ofNat_Int], by omega⟩
    | false =>
      have hb' : x[i]? = some false := by rw [List.getElem?_eq_getElem hi, hb]
      obtain ⟨u, hu, hu1, hus⟩ := body_zero hs hi hb'
      obtain ⟨t, ht, ht1, ht2, hts⟩ := ih (i + 1) u hu1 (by omega)
        (by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hpre j hj
          · exact hb')
      exact ⟨t, Big.fix_again hu ht, ht1, ht2, by omega⟩

theorem spec (x : List Bool) :
    ∃ f, (run program.code f (init x)).status = .halted ∧
      (run program.code f (init x)).steps ≤ 5 * x.length + 8 ∧
      Correct x (run program.code f (init x)) := by
  have hs0 : AtLoop x 0 0 (setup x) := by
    constructor <;> simp only [setup, exec, Op.instr, State.next, State.cells?, init, State.init, initRegs, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, Nat.reduceAdd, Int.cast_ofNat_Int, setReg, reduceCtorEq, Nat.zero_ne_one, Nat.reduceEqDiff]
  have hst : (setup x).steps = 5 := by
    simp only [setup, exec, Op.instr, State.next, State.cells?, init, State.init, initRegs, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, Nat.reduceAdd, Int.cast_ofNat_Int]
  obtain ⟨t, ht, ht1, ht2, hts⟩ := scan_spec x x.length 0 _ hs0 (by omega) (by intro j hj; omega)
  have hb : Big program.main (init x) (exec (Op.copy 0 5).instr t) := by
    rw [program_main]
    refine Big.seq (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_)
      (Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_)
        (Big.block_cons (Big.op _ _ ?_) (Big.block_cons ht (Big.skip _))))))) (Big.op _ _ ?_)
    all_goals simp only [exec, Op.instr, State.cells?, init, State.init, initRegs, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_cons_zero, Option.map_some, State.next, Nat.reduceAdd, Int.cast_ofNat_Int, ht1]
  obtain ⟨f, hf, hfs, hfr, -⟩ := Program.run hb rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    have : (exec (Op.copy 0 5).instr t).steps = t.steps + 1 := by simp only [exec, Op.instr, State.next, Nat.add_left_cancel_iff]
    omega
  · simp only [Correct, hfr, exec, Op.instr, State.next, ht2, setReg, ↓reduceIte]

theorem certificate : Certified problem program 13 1 :=
  certify_of_linear program 5 8 (by decide +kernel) (by decide +kernel) spec

end BetterBoundSubmission
