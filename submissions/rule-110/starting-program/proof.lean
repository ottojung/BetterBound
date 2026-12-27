import BetterBound.Problems.Rule110
import BetterBound.Certify

/-! # The starting program for `rule-110`

It plays all rounds in the vector it is given. A cell's new colour goes one place to the left of
its old one, where the old colour is no longer needed, so the row always starts at place 0.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.Rule110

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- The heap: the row, and after it whatever is left from longer rows. -/
def cells (row : List Bool) : Heap := [row.map .bool]

theorem turns_spec (H : Heap) (a b c : Bool) (s : Nat) :
    Calls program 0 [.bool a, .bool b, .bool c] ⟨H, s⟩ fun v u =>
      v = .bool (turnsBlack a b c) ∧ u.heap = H ∧ u.steps ≤ s + 6 := by
  enter
  cases a <;> cases b <;> cases c <;> simp [turnsBlack]

/-- What a cell costs, with numbers up to `N`. -/
def perCell (N : Nat) : Nat := 40 + 4 * N.log2

/-- `sweep` with `k` cells to go. `new` is done, and `old` are the old colours from here on. -/
theorem sweep_spec {N : Nat} (k : Nat) : ∀ (new old rest : List Bool) (s : Nat),
    old.length = k + 2 → new.length + k + 2 ≤ N →
    Calls program 1 [.vec 0, .int new.length, .int (new.length + k : Nat)]
      ⟨cells (new ++ (old ++ rest)), s⟩ fun _ u =>
        (∃ rest', u.heap = cells (new ++ (next old ++ rest'))) ∧
          u.steps ≤ s + k * perCell N + N.log2 + 4 := by
  induction k with
  | zero =>
    intro new old rest s ho hN
    have h1 : shorter new.length new.length ≤ N.log2 := shorter_log (by omega)
    obtain ⟨a, b, rfl⟩ : ∃ a b, old = [a, b] := by
      match old, ho with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    enter [Nat.lt_irrefl]
    exact ⟨⟨a :: b :: rest, by simp [cells, next]⟩, by omega⟩
  | succ k ih =>
    intro new old rest s ho hN
    obtain ⟨a, b, c, old, rfl⟩ : ∃ a b c old', old = a :: b :: c :: old' := by
      match old, ho with
      | a :: b :: c :: old, _ => exact ⟨a, b, c, old, rfl⟩
    have h1 : shorter new.length (new.length + (k + 1) : Nat) ≤ N.log2 := shorter_log (by omega)
    have h2 : longest new.length 1 (new.length + 1 : Nat) ≤ N.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h3 : longest new.length 2 (new.length + 2 : Nat) ≤ N.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h4 : (k + 1) * perCell N = k * perCell N + (40 + 4 * N.log2) := Nat.succ_mul ..
    have c0 : ((new ++ (a :: b :: c :: old ++ rest)).map Val.bool)[new.length]? = some (.bool a) := by
      simp
    have c1 : ((new ++ (a :: b :: c :: old ++ rest)).map Val.bool)[new.length + 1]? =
        some (.bool b) := by simp [List.getElem?_append_right]
    have c2 : ((new ++ (a :: b :: c :: old ++ rest)).map Val.bool)[new.length + 2]? =
        some (.bool c) := by simp [List.getElem?_append_right]
    have hl : new.length < ((new ++ (a :: b :: c :: old ++ rest)).map Val.bool).length := by simp
    unfold cells
    enter [c0, c1, c2]
    rw [ite_eq_left (by omega)]
    refine (turns_spec _ _ _ _ _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, hs⟩
    step
    refine ⟨by simp, ?_⟩
    have ih := fun s => ih (new ++ [turnsBlack a b c]) (b :: c :: old) rest s
      (by simp at ho ⊢; omega) (by simp; omega)
    have e : ((new ++ (a :: b :: c :: old ++ rest)).map Val.bool).set new.length
        (.bool (turnsBlack a b c)) =
        (new ++ [turnsBlack a b c] ++ (b :: c :: old ++ rest)).map .bool := by
      simp [List.set_append_right]
    simp only [cells, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      ← e] at ih
    rw [show new.length + 1 + k = new.length + (k + 1) by omega] at ih
    refine (ih _).mono fun v u ⟨⟨rest', h5⟩, h6⟩ => ⟨⟨rest', ?_⟩, by simp only at hs; omega⟩
    rw [h5]; simp [next]

theorem next_length : ∀ (k : Nat) (row : List Bool), row.length = k + 2 → (next row).length = k
  | 0, [_, _], _ => rfl
  | k + 1, a :: b :: c :: row, h => by
    simp only [next, List.length_cons] at h ⊢
    rw [next_length k (b :: c :: row) (by simp; omega)]

/-- What a round costs beside its cells. -/
def perRound (N : Nat) : Nat := 40 + 40 * N.log2

/-- `play` with `r` rounds to go. -/
theorem play_spec {N : Nat} (r : Nat) : ∀ (row rest : List Bool) (s : Nat),
    row.length = 2 * r + 1 → 2 * r + 1 ≤ N →
    Calls program 2 [.vec 0, .int (2 * r + 1 : Nat)] ⟨cells (row ++ rest), s⟩ fun v u =>
      (∃ b, v = .bool b ∧ after r row = [b]) ∧
        u.steps ≤ s + r * r * perCell N + r * perRound N + 40 := by
  induction r with
  | zero =>
    intro row rest s hr hN
    obtain ⟨b, rfl⟩ : ∃ b, row = [b] := List.length_eq_one_iff.mp (by simpa using hr)
    enter
    simp [cells, after, shorter]
  | succ r ih =>
    intro row rest s hr hN
    have h1 : shorter (2 * (r + 1) + 1 : Nat) 1 ≤ N.log2 := shorter_log (by omega)
    have h2 : longest (2 * (r + 1) + 1 : Nat) 2 (2 * r + 1 : Nat) ≤ N.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h3 : (r + 1) * (r + 1) * perCell N = r * r * perCell N + (2 * r + 1) * perCell N := by
      ring
    have h4 : (r + 1) * perRound N = r * perRound N + (40 + 40 * N.log2) := Nat.succ_mul ..
    have sweep := fun s => sweep_spec (N := N) (2 * r + 1) [] row rest s (by omega)
      (by simp; omega)
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at sweep
    enter
    rw [ite_eq_right (by omega)]
    rw [show ((2 * (r + 1) + 1 : Nat) : Int) - 2 = (2 * r + 1 : Nat) by omega]
    refine (sweep _).mono ?_
    rintro _ ⟨_, _⟩ ⟨⟨rest', rfl⟩, hs⟩
    step
    rw [show ((2 * (r + 1) + 1 : Nat) : Int) - 2 = (2 * r + 1 : Nat) by omega]
    exact (ih (next row) rest' _ (next_length _ _ (by omega)) (by omega)).mono
      fun v u ⟨h5, h6⟩ => ⟨h5, by simp only at hs; omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) (row : List Bool) (h : row.length = 2 * n + 1) :
    program.Answers (args row) fun d k => Correct n row d ∧
      k ≤ n * n * perCell (2 * n + 1) + n * perRound (2 * n + 1) + 43 := by
  have play := fun s => play_spec (N := 2 * n + 1) n row [] s h (Nat.le_refl _)
  simp only [Program.Answers, args, putAll, Data.put, putAll_bools]
  simp only [cells, List.append_nil] at play
  enter [h]
  refine (play _).mono ?_
  rintro _ ⟨_, _⟩ ⟨⟨b, rfl, hb⟩, hs⟩
  exact ⟨.bool b, rfl, Data.says_bool (by simp [hb]), by simp only at hs ⊢; omega⟩

/-- The size of an input, which decides how likely it is: the number of rounds. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 1000 := sizedBy_sized Row 1000

theorem bound (n : ℕ) : n * n * perCell (2 * n + 1) + n * perRound (2 * n + 1) + 43 =
    Lists.polyAt [43, 40, 40] n + Lists.polyAt [0, 40, 4] n * (2 * n + 1).log2 := by
  simp only [Lists.polyAt, perCell, perRound]; ring

#eval ([9, 10, 11, 12, 13] : List Nat).map fun k =>
  (Lists.polyMean 1000 (Lists.logP [43, 40, 40] [0, 40, 4] 2 1 k) : Rat) / 2 ^ k

theorem certificate : Certified problem program 400000000 1 :=
  sizedBy.certify [43, 40, 40] [0, 40, 4] 2 1 12
    (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x.1 x.2.toList x.2.toList_length).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, h2.trans (bound _).le⟩)
    (by decide +kernel)

end Submission
