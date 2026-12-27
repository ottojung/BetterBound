import BetterBound.Problems.HalvingGame
import BetterBound.Certify

/-! # The starting program for `halving-game`

It plays the game from its end. Of every four cells it works out who wins if only these are left,
and writes that down in the place of the row's next cell. So the row gets four times shorter with
each pass, until one cell is left.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.HalvingGame

namespace Submission

def program : Program := scheme_file! "program.scm"

/-! ## From the end to the start -/

/-- Who wins each four cells. -/
def fours : List Bool → List Bool
  | a :: b :: c :: d :: rest => ((a && b) || (c && d)) :: fours rest
  | _ => []

theorem fours_length : ∀ (m : Nat) (row : List Bool), row.length = 4 * m → (fours row).length = m
  | 0, [], _ => rfl
  | m + 1, a :: b :: c :: d :: row, h => by
    simp only [fours, List.length_cons] at h ⊢
    rw [fours_length m row (by omega)]

theorem fours_append : ∀ (m : Nat) (x y : List Bool), x.length = 4 * m →
    fours (x ++ y) = fours x ++ fours y
  | 0, [], _, _ => rfl
  | m + 1, a :: b :: c :: d :: x, y, h => by
    simp only [List.length_cons] at h
    simp only [List.cons_append, fours]
    rw [fours_append m x y (by omega)]

/-- A row of 4 m cells is four rows of m. -/
theorem split (m : Nat) (row : List Bool) (h : row.length = 4 * m) :
    ∃ p q r s : List Bool, row = (p ++ q) ++ (r ++ s) ∧
      p.length = m ∧ q.length = m ∧ r.length = m ∧ s.length = m := by
  refine ⟨row.take m, (row.drop m).take m, (row.drop (2 * m)).take m, row.drop (3 * m), ?_,
    by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
  have e1 : (row.drop m).drop m = row.drop (2 * m) := by rw [List.drop_drop]; congr 1; omega
  have e2 : (row.drop (2 * m)).drop m = row.drop (3 * m) := by rw [List.drop_drop]; congr 1; omega
  rw [List.append_assoc, ← e2, List.take_append_drop, ← e1, List.take_append_drop,
    List.take_append_drop]

theorem halves_append {x y : List Bool} (h : x.length = y.length) : halves (x ++ y) = [x, y] := by
  have : (x ++ y).length / 2 = x.length := by simp; omega
  simp only [halves, this]; simp

/-- The first player wins if both players' choices lead there. -/
theorem wins_four {k m : Nat} {p q r s : List Bool} (h1 : p.length = m) (h2 : q.length = m)
    (h3 : r.length = m) (h4 : s.length = m) :
    Wins (k + 1) ((p ++ q) ++ (r ++ s)) ↔ (Wins k p ∧ Wins k q) ∨ (Wins k r ∧ Wins k s) := by
  rw [Wins, halves_append (by simp; omega)]
  simp [halves_append (h1.trans h2.symm), halves_append (h3.trans h4.symm)]

theorem wins_fours (k : Nat) : ∀ row : List Bool, row.length = 4 ^ (k + 1) →
    (Wins (k + 1) row ↔ Wins k (fours row)) := by
  induction k with
  | zero =>
    intro row h
    match row, h with
    | [a, b, c, d], _ => cases a <;> cases b <;> cases c <;> cases d <;> simp [Wins, halves, fours]
  | succ k ih =>
    intro row h
    have hp : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    obtain ⟨p, q, r, s, rfl, h1, h2, h3, h4⟩ := split (4 ^ (k + 1)) row (by rw [h]; ring)
    rw [wins_four h1 h2 h3 h4, ih p h1, ih q h2, ih r h3, ih s h4,
      fours_append (2 * 4 ^ k) _ _ (by simp; omega), fours_append (4 ^ k) p q (by omega),
      fours_append (4 ^ k) r s (by omega),
      wins_four (fours_length (4 ^ k) p (by omega)) (fours_length (4 ^ k) q (by omega))
        (fours_length (4 ^ k) r (by omega)) (fours_length (4 ^ k) s (by omega))]

/-! ## The program does that -/

/-- The heap: the row, and after it whatever is left from longer rows. -/
def cells (row : List Bool) : Heap := [row.map .bool]

theorem four_spec (H : Heap) (a b c d : Bool) (s : Nat) :
    Calls program 0 [.bool a, .bool b, .bool c, .bool d] ⟨H, s⟩ fun v u =>
      v = .bool ((a && b) || (c && d)) ∧ u.heap = H ∧ u.steps ≤ s + 8 := by
  enter
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- What four cells cost, with numbers up to `N`. -/
def perFour (N : Nat) : Nat := 47 + 6 * N.log2

/-- `sweep` with `k` times four cells to go. `new` is done, `gap` holds old cells that are done
with, and `old` is the rest of the row. -/
theorem sweep_spec {N : Nat} (k : Nat) : ∀ (new gap old rest : List Bool) (i s : Nat),
    old.length = 4 * k → i = new.length + gap.length → i + 4 * k ≤ N →
    Calls program 1 [.vec 0, .int i, .int new.length, .int (i + 4 * k : Nat)]
      ⟨cells (new ++ (gap ++ (old ++ rest))), s⟩ fun v u => v = .int (new.length + k : Nat) ∧
        (∃ rest', u.heap = cells (new ++ (fours old ++ rest'))) ∧
          u.steps ≤ s + k * perFour N + N.log2 + 6 := by
  induction k with
  | zero =>
    intro new gap old rest i s ho hi hN
    have h1 : shorter i i ≤ N.log2 := shorter_log (by omega)
    obtain rfl : old = [] := List.length_eq_zero_iff.mp (by omega)
    enter
    exact ⟨⟨gap ++ rest, by simp [cells, fours]⟩, by omega⟩
  | succ k ih =>
    intro new gap old rest i s ho hi hN
    obtain ⟨a, b, c, d, old, rfl⟩ : ∃ a b c d old', old = a :: b :: c :: d :: old' := by
      match old, ho with
      | a :: b :: c :: d :: old, _ => exact ⟨a, b, c, d, old, rfl⟩
    have h1 : shorter i (i + 4 * (k + 1) : Nat) ≤ N.log2 := shorter_log (by omega)
    have h2 : longest i 1 (i + 1 : Nat) ≤ N.log2 := longest_log (by omega) (by omega) (by omega)
    have h3 : longest i 2 (i + 2 : Nat) ≤ N.log2 := longest_log (by omega) (by omega) (by omega)
    have h4 : longest i 3 (i + 3 : Nat) ≤ N.log2 := longest_log (by omega) (by omega) (by omega)
    have h5 : longest i 4 (i + 4 : Nat) ≤ N.log2 := longest_log (by omega) (by omega) (by omega)
    have h6 : longest new.length 1 (new.length + 1 : Nat) ≤ N.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h7 : (k + 1) * perFour N = k * perFour N + (47 + 6 * N.log2) := Nat.succ_mul ..
    -- the first cell after `new`, whichever it is, makes room
    obtain ⟨x, gap', hg, hl⟩ : ∃ x gap', gap ++ [a, b, c, d] = x :: gap' ∧
        gap'.length = gap.length + 3 := by
      cases gap with
      | nil => exact ⟨a, [b, c, d], rfl, rfl⟩
      | cons x gap => exact ⟨x, gap ++ [a, b, c, d], rfl, by simp⟩
    have row : new ++ (gap ++ a :: b :: c :: d :: (old ++ rest)) =
        new ++ (x :: gap' ++ (old ++ rest)) := by rw [← hg]; simp
    have get (j : Nat) (v : Bool) (h : ([a, b, c, d] : List Bool)[j]? = some v) :
        ((new ++ (gap ++ a :: b :: c :: d :: (old ++ rest))).map Val.bool)[i + j]? =
          some (.bool v) := by
      have hj : j < 4 := (List.getElem?_eq_some_iff.mp h).1
      rw [List.getElem?_map, hi, List.getElem?_append_right (by omega),
        show new.length + gap.length + j - new.length = gap.length + j by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        show a :: b :: c :: d :: (old ++ rest) = [a, b, c, d] ++ (old ++ rest) by simp,
        List.getElem?_append_left (by simpa using hj), h]
      rfl
    have c0 := get 0 a rfl
    have c1 := get 1 b rfl
    have c2 := get 2 c rfl
    have c3 := get 3 d rfl
    rw [Nat.add_zero] at c0
    unfold cells
    enter [c0, c1, c2, c3]
    rw [ite_eq_right (by omega)]
    refine (four_spec _ _ _ _ _ _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, hs⟩
    step
    refine ⟨by simp, ?_⟩
    have e : ((new ++ (gap ++ a :: b :: c :: d :: (old ++ rest))).map Val.bool).set new.length
        (.bool ((a && b) || (c && d))) =
        (new ++ [(a && b) || (c && d)] ++ (gap' ++ (old ++ rest))).map .bool := by
      rw [row]; simp [List.set_append_right]
    have ih := fun s => ih (new ++ [(a && b) || (c && d)]) gap' old rest (i + 4) s
      (by simp at ho; omega) (by simp; omega) (by omega)
    simp only [cells, ← e] at ih
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at ih
    rw [show i + 4 + 4 * k = i + 4 * (k + 1) by omega,
      show new.length + 1 + k = new.length + (k + 1) by omega] at ih
    refine (ih _).mono fun v u ⟨h8, ⟨rest', h9⟩, h10⟩ =>
      ⟨h8, ⟨rest', ?_⟩, by simp only at hs; omega⟩
    rw [h9]; simp [fours]

/-- How many fours all passes look at together. -/
def all : Nat → Nat
  | 0 => 0
  | k + 1 => 4 ^ k + all k

theorem all_eq (k : Nat) : 3 * all k + 1 = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [all, Nat.pow_succ]; omega

/-- What a pass costs beside its cells. -/
def perPass (N : Nat) : Nat := 14 + N.log2

/-- `play` with `k` passes to go. -/
theorem play_spec {N : Nat} (k : Nat) : ∀ (row rest : List Bool) (s : Nat),
    row.length = 4 ^ k → 4 ^ k ≤ N →
    Calls program 2 [.vec 0, .int (4 ^ k : Nat)] ⟨cells (row ++ rest), s⟩ fun v u =>
      (∃ b, v = .bool b ∧ (b = true ↔ Wins k row)) ∧
        u.steps ≤ s + all k * perFour N + k * perPass N + 8 := by
  induction k with
  | zero =>
    intro row rest s hr hN
    obtain ⟨b, rfl⟩ : ∃ b, row = [b] := List.length_eq_one_iff.mp (by simpa using hr)
    have : shorter 1 1 = 0 := rfl
    enter [Nat.pow_zero]
    simp [cells, Wins, this]
  | succ k ih =>
    intro row rest s hr hN
    have hp : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    have h0 : 0 < 4 ^ k := by positivity
    have h1 : shorter (4 * 4 ^ k : Nat) 1 ≤ 0 := shorter_le (by omega)
    have h3 : all (k + 1) * perFour N = 4 ^ k * perFour N + all k * perFour N := by
      rw [all]; ring
    have h4 : (k + 1) * perPass N = k * perPass N + (14 + N.log2) := Nat.succ_mul ..
    have sweep := fun s => sweep_spec (N := N) (4 ^ k) [] [] row rest 0 s (by omega) rfl (by omega)
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at sweep
    rw [hp]
    enter
    rw [ite_eq_right (by omega)]
    refine (sweep _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, ⟨rest', rfl⟩, hs⟩
    step
    refine (ih (fours row) rest' _ (fours_length _ _ (by omega)) (by omega)).mono
      fun v u ⟨⟨b, h5, h6⟩, h7⟩ => ⟨⟨b, h5, ?_⟩, by simp only at hs; omega⟩
    rw [h6, wins_fours k row hr]

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (k N : Nat) (row : List Bool) (h : row.length = 4 ^ k) (hN : 4 ^ k ≤ N) :
    program.Answers (args row) fun d n => Correct k row d ∧
      n ≤ all k * perFour N + k * perPass N + 12 := by
  have play := fun s => play_spec k row [] s h hN
  simp only [Program.Answers, args, putAll, Data.put, putAll_bools]
  simp only [cells, List.append_nil] at play
  enter [h]
  refine (play _).mono ?_
  rintro _ ⟨_, _⟩ ⟨⟨b, rfl, hb⟩, hs⟩
  exact ⟨.bool b, rfl, Data.says_bool hb, by simp only at hs ⊢; omega⟩

/-! ## The average -/

/-- The size of an input, which decides how likely it is: the number n that was drawn. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 1000 := sizedBy_sized Row 1000

theorem length_le (n : ℕ) : 4 ^ turns n ≤ n + 1 := by
  calc 4 ^ turns n = 2 ^ (2 * turns n) := by rw [Nat.pow_mul]
    _ ≤ 2 ^ (n + 1).log2 := Nat.pow_le_pow_right (by omega) (by unfold turns; omega)
    _ ≤ n + 1 := Nat.log2_self_le (by omega)

theorem bound (n : ℕ) : 6 * (all (turns n) * perFour (n + 1) + turns n * perPass (n + 1) + 12) ≤
    Lists.logsAt [[72, 94], [42, 12], [3]] n (1 * n + 1).log2 := by
  have h1 : 3 * all (turns n) ≤ n := by have := all_eq (turns n); have := length_le n; omega
  have h2 : 2 * turns n ≤ (n + 1).log2 := by unfold turns; omega
  calc _ = 2 * ((3 * all (turns n)) * perFour (n + 1)) +
        3 * ((2 * turns n) * perPass (n + 1)) + 72 := by ring
    _ ≤ 2 * (n * perFour (n + 1)) + 3 * ((n + 1).log2 * perPass (n + 1)) + 72 := by gcongr
    _ = _ := by simp only [Lists.logsAt, Lists.polyAt, perFour, perPass, one_mul]; ring

#eval ([8, 9, 10, 11, 12] : List Nat).map fun k =>
  (Lists.polyMean 1000 (Lists.logsP 1 1 k [[72, 94], [42, 12], [3]]) : Rat) / (2 ^ (k * 3) * 6)

theorem certificate : Certified problem program 100000 1 :=
  sizedBy.certify_logs 6 [[72, 94], [42, 12], [3]] 1 1 10
    (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec (turns x.1) (x.1 + 1) (HalvingGame.cells x.2) (by simp [HalvingGame.cells]) (length_le _)).mono
      fun d n ⟨h1, h2⟩ => ⟨h1, (Nat.mul_le_mul_left 6 h2).trans (bound _)⟩)
    (by decide +kernel)

end Submission
