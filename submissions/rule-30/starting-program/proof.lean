import BetterBound.Problems.Rule30
import BetterBound.Certify
import BetterBound.Library.Counting

/-! # The starting program for `rule-30`

It makes a row of 2n + 2 cells, wide enough that nothing black reaches the last one, and
plays all n steps on the whole row. A step goes along the row from the left and remembers the
old colour of the cell it has just changed.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.Rule30

namespace Submission

def program : Program := scheme_file! "program.scm"

/-! ## The row of cells -/

/-- After t steps, nothing further than t places from the middle is black. -/
theorem black_far : ∀ (t : Nat) (i : Int), t < i.natAbs → black t i = false
  | 0, i, h => by simp only [black, decide_eq_false_iff_not]; omega
  | t + 1, i, h => by
    rw [black, black_far t (i - 1) (by omega), black_far t i (by omega),
      black_far t (i + 1) (by omega)]
    rfl

/-- The row in the middle of a step: the cells before place `p` have their colours after
t + 1 steps, and the others still have those after `t` steps. The middle cell is at place n. -/
def Mid (n t p : Nat) (row : List Bool) : Prop := row.length = 2 * n + 2 ∧
  ∀ i, i < 2 * n + 2 → row[i]? = some (black (if i < p then t + 1 else t) ((i : Int) - n))

theorem Mid.next {n t p : Nat} {row : List Bool} (h : Mid n t p row) :
    Mid n t (p + 1) (row.set p (black (t + 1) ((p : Int) - n))) := by
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  rw [List.getElem?_set, h.1]
  split
  · next e => subst e; rw [ite_eq_left hi, ite_eq_left (by omega)]
  · next e =>
    rw [h.2 i hi]
    by_cases hp : i < p
    · rw [ite_eq_left hp, ite_eq_left (by omega)]
    · rw [ite_eq_right hp, ite_eq_right (by omega)]

/-- The last cell stays white, so a step is done when all cells before it are. -/
theorem Mid.done {n t : Nat} {row : List Bool} (ht : t < n) (h : Mid n t (2 * n + 1) row) :
    Mid n (t + 1) 0 row := by
  refine ⟨h.1, fun i hi => ?_⟩
  rw [h.2 i hi, ite_eq_right (Nat.not_lt_zero i)]
  split
  · rfl
  · rw [black_far t _ (by omega), black_far (t + 1) _ (by omega)]

theorem start_row (n : Nat) : Mid n 0 0 ((List.replicate (2 * n + 2) false).set n true) := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.getElem?_set, List.length_replicate, List.getElem?_replicate, ite_eq_left hi]
  simp only [black, Nat.not_lt_zero, ite_false]
  split
  · next e => subst e; rw [ite_eq_left hi]; simp
  · next e => simp only [Option.some.injEq]; symm; rw [decide_eq_false_iff_not]; omega

/-! ## The program does that -/

/-- The heap with the cells of the row. -/
def cells (row : List Bool) : Heap := [row.map .bool]

theorem turns_spec (H : Heap) (a b c : Bool) (s : Nat) :
    Calls program 0 [.bool a, .bool b, .bool c] ⟨H, s⟩ fun v u =>
      v = .bool (a ^^ (b || c)) ∧ u.heap = H ∧ u.steps ≤ s + 6 := by
  enter
  cases a <;> cases b <;> cases c <;> simp

/-- `sweep` with `k` more cells to change. -/
theorem sweep_spec {n t : Nat} (k : Nat) : ∀ i row s, i + k = 2 * n + 1 → Mid n t i row →
    Calls program 1 [.vec 0, .int i, .bool (black t ((i : Int) - n - 1))] ⟨cells row, s⟩
      fun _ u => ∃ row', u.heap = cells row' ∧ Mid n t (2 * n + 1) row' ∧
        u.steps + 4 * logs i ≤ s + 35 * k + 4 * logs (2 * n + 1) + 2 * (2 * n + 2).log2 + 9 := by
  induction k with
  | zero =>
    intro i row s hi h
    obtain rfl : i = 2 * n + 1 := by omega
    have h1 : longest (2 * n + 1 : Nat) 1 (2 * n + 2 : Nat) ≤ (2 * n + 2).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h2 : shorter (2 * n + 2 : Nat) (2 * n + 2 : Nat) ≤ (2 * n + 2).log2 :=
      shorter_log (by omega)
    unfold cells
    enter [h.1, Nat.lt_irrefl]
    exact ⟨row, rfl, h, by omega⟩
  | succ k ih =>
    intro i row s hi h
    have h1 : longest i 1 (i + 1 : Nat) ≤ (i + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h2 : shorter (i + 1 : Nat) (2 * n + 2 : Nat) ≤ (i + 1).log2 := shorter_log (by omega)
    have h3 : logs (i + 1) = logs i + (i + 1).log2 := rfl
    have here : (row.map Val.bool)[i]? = some (.bool (black t ((i : Int) - n))) := by
      rw [List.getElem?_map, h.2 i (by omega), ite_eq_right (Nat.lt_irrefl i)]; rfl
    have right : (row.map Val.bool)[i + 1]? = some (.bool (black t ((i : Int) - n + 1))) := by
      rw [List.getElem?_map, h.2 (i + 1) (by omega), ite_eq_right (by omega),
        show ((i + 1 : Nat) : Int) - n = (i : Int) - n + 1 by omega]; rfl
    unfold cells
    enter [h.1, here, right]
    rw [ite_eq_left (by omega)]
    refine (turns_spec _ _ _ _ _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, hs⟩
    step [h.1]
    refine ⟨by omega, ?_⟩
    have ih := fun s => ih (i + 1) _ s (by omega) h.next
    unfold cells at ih
    rw [show ((i + 1 : Nat) : Int) - n - 1 = (i : Int) - n by omega, List.map_set, black] at ih
    exact (ih _).mono fun v u ⟨row', h4, h5, h6⟩ => ⟨row', h4, h5, by simp only at hs; omega⟩

/-- What one step of the row costs. -/
def perStep (n : Nat) : Nat := 35 * (2 * n + 1) + 4 * logs (2 * n + 1) + 3 * (2 * n + 2).log2 + 18

/-- `play` with `k` more steps to go. -/
theorem play_spec {n : Nat} (k : Nat) : ∀ t row s, t + k = n → Mid n t 0 row →
    Calls program 2 [.vec 0, .int k] ⟨cells row, s⟩ fun _ u =>
      ∃ row', u.heap = cells row' ∧ Mid n n 0 row' ∧ u.steps ≤ s + k * perStep n + 4 := by
  induction k with
  | zero =>
    intro t row s ht h
    obtain rfl : t = n := by omega
    enter
    exact ⟨row, rfl, h, by omega⟩
  | succ k ih =>
    intro t row s ht h
    have h1 : longest (k + 1 : Nat) 1 k ≤ (2 * n + 2).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h2 : (k + 1) * perStep n = k * perStep n + (35 * (2 * n + 1) + 4 * logs (2 * n + 1) +
      3 * (2 * n + 2).log2 + 18) := Nat.succ_mul ..
    have sweep := fun s => sweep_spec (t := t) (2 * n + 1) 0 row s (Nat.zero_add _) h
    rw [black_far t _ (by omega)] at sweep
    enter
    rw [ite_eq_left (by omega)]
    refine (sweep _).mono ?_
    rintro _ ⟨_, _⟩ ⟨row', rfl, h3, hs⟩
    step
    exact (ih (t + 1) row' _ (by omega) (h3.done (by omega))).mono fun v u ⟨r, h4, h5, h6⟩ =>
      ⟨r, h4, h5, by simp only [show logs 0 = 0 from rfl] at hs; omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : program.Answers (args n) fun d k =>
    Correct n d ∧ k ≤ n * perStep n + 2 * n + 2 * (2 * n + 2).log2 + 21 := by
  have h1 : longest n n (n + n : Nat) ≤ (2 * n + 2).log2 :=
    longest_log (by omega) (by omega) (by omega)
  have h2 : longest (n + n : Nat) 2 (n + (n + 2) : Nat) ≤ (2 * n + 2).log2 :=
    longest_log (by omega) (by omega) (by omega)
  have h3 : ((List.replicate (n + (n + 2)) (Val.bool false)).set n (.bool true)) =
      ((List.replicate (2 * n + 2) false).set n true).map .bool := by
    rw [List.map_set, List.map_replicate, Nat.two_mul, Nat.add_assoc]
  have play := fun s => play_spec n 0 _ s (Nat.zero_add n) (start_row n)
  unfold cells at play
  simp only [Program.Answers, args, putAll, Data.put]
  enter [h3, List.length_replicate]
  refine ⟨by omega, (play _).mono ?_⟩
  rintro _ ⟨_, _⟩ ⟨row, rfl, h, hs⟩
  have middle : (row.map Val.bool)[n]? = some (.bool (black n 0)) := by
    rw [List.getElem?_map, h.2 n (by omega), ite_eq_right (Nat.not_lt_zero n), Int.sub_self]; rfl
  step [middle]
  exact ⟨.bool _, rfl, Data.says_bool Iff.rfl, by simp only at hs; omega⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 100000 := sizedBy_nat 100000

/-- The program's bound, as polynomials in n and its logarithm. -/
theorem bound (n : ℕ) : n * perStep n + 2 * n + 2 * (2 * n + 2).log2 + 21 ≤
    Lists.polyAt [21, 55, 62] n + Lists.polyAt [2, 11, 8] n * (2 * n + 2).log2 := by
  have h : perStep n ≤ 62 * n + 53 + (8 * n + 11) * (2 * n + 2).log2 := by
    have h1 := logs_le (2 * n + 1)
    have h2 : (2 * n + 1 + 1) * (2 * n + 1).log2 ≤ (2 * n + 2) * (2 * n + 2).log2 :=
      Nat.mul_le_mul_left _ (log2_mono (by omega))
    unfold perStep; linarith
  calc _ ≤ n * (62 * n + 53 + (8 * n + 11) * (2 * n + 2).log2) + 2 * n +
        2 * (2 * n + 2).log2 + 21 := by gcongr
    _ = _ := by simp only [Lists.polyAt]; ring

/-- The program takes at most 4,303,158,311,624 steps on average. -/
theorem certificate : Certified problem program 4303158311624 1 :=
  sizedBy.certify [21, 55, 62] [2, 11, 8] 2 2 19
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

end Submission
