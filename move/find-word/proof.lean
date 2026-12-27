import BetterBound.Problems.FindWord
import BetterBound.Certify

/-! # The starting program for `find-word`

It tries every place in the text where the word could start, and compares all 16 values
there.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.FindWord

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- The word starts at place `p` of the text. -/
def At (word text : List Bool) (p : Nat) : Prop :=
  p + 16 ≤ text.length ∧ ∀ j, j < 16 → word[j]? = text[p + j]?

theorem appears_iff {word : List Bool} (text : List Bool) (hw : word.length = 16) :
    Appears word text ↔ ∃ p, At word text p := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a.length, by simp [hw], fun j hj => ?_⟩
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · rintro ⟨p, hp, h⟩
    refine ⟨text.take p, (text.drop p).drop 16, ?_⟩
    have : (text.drop p).take 16 = word := by
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_take]
      split
      · next hj => rw [List.getElem?_drop, h j hj]
      · rw [List.getElem?_eq_none (by omega)]
    rw [← this, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem same_spec (a b : Bool) (s : State) :
    Calls program 0 [.bool a, .bool b] s fun v s' =>
      v = .bool (a == b) ∧ s'.heap = s.heap ∧ s'.steps ≤ s.steps + 4 := by
  enter; cases a <;> cases b <;> simp

/-- What comparing two values costs in a text of `n` values. -/
def perValue (n : Nat) : Nat := 37 + (n + 16).log2

theorem compare_spec {word text : List Bool} (hw : word.length = 16) {p : Nat}
    (hp : p + 16 ≤ text.length) (k i t : Nat) (hk : i + k = 16) (same : Bool) :
    Calls program 1 [.vec 0, .vec 1, .int p, .int i, .bool same]
      ⟨[word.map .bool, text.map .bool], t⟩ fun v s =>
      s.heap = [word.map .bool, text.map .bool] ∧ s.steps ≤ t + k * perValue text.length + 9 ∧
        ∃ r, v = .bool r ∧
          (r = true ↔ same = true ∧ ∀ j, i ≤ j → j < 16 → word[j]? = text[p + j]?) := by
  have he : shorter i 16 ≤ 4 := shorter_le (by omega)
  induction k generalizing i t same with
  | zero =>
    enter
    simp [show i = 16 by omega] at he ⊢
    exact ⟨by omega, fun _ j _ _ => by omega⟩
  | succ k ih =>
    have h1 : longest i 1 (i + 1 : Nat) ≤ 4 := longest_le (by omega) (by omega) (by omega)
    have h2 : longest p i (p + i : Nat) ≤ (text.length + 16).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have hr : (k + 1) * perValue text.length = k * perValue text.length +
      (37 + (text.length + 16).log2) := Nat.succ_mul ..
    have hx : word[i]? = some word[i] := by simp
    have hy : text[p + i]? = some text[p + i] := by simp
    have hx' : (word.map Val.bool)[i]? = some (.bool word[i]) := by simp
    have hy' : (text.map Val.bool)[p + i]? = some (.bool text[p + i]) := by simp
    enter [hx', hy']
    rw [ite_eq_right (by omega)]
    refine (same_spec _ _ _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h⟩
    step
    split
    · next hd =>
      refine (ih (i + 1) _ (by omega) false (shorter_le (by omega))).mono
        fun v s ⟨h3, h4, r, h5, h6⟩ => ⟨h3, by simp only at h; omega, r, h5, h6.trans ?_⟩
      refine ⟨fun h => absurd h.1 (by simp), fun h => ?_⟩
      have := h.2 i (Nat.le_refl i) (by omega)
      rw [hx, hy] at this; simp_all
    · next hd =>
      refine (ih (i + 1) _ (by omega) same (shorter_le (by omega))).mono
        fun v s ⟨h3, h4, r, h5, h6⟩ => ⟨h3, by simp only at h; omega, r, h5, h6.trans ?_⟩
      refine ⟨fun h => ⟨h.1, fun j h7 h8 => ?_⟩, fun h => ⟨h.1, fun j h7 => h.2 j (by omega)⟩⟩
      by_cases e : i = j
      · subst e; rw [hx, hy]; simpa using hd
      · exact h.2 j (by omega) h8

/-- What trying one place costs in a text of `n` values. -/
def perPlace (n : Nat) : Nat := 16 * perValue n + 28 + 3 * (n + 16).log2

/-- `n` places are left, or fewer, and the word is at none of the places before `p`. -/
theorem search_spec {word text : List Bool} (hw : word.length = 16) (n p t : Nat)
    (hn : text.length < p + n + 16) (hl : p ≤ text.length)
    (hp : ∀ q, q < p → ¬ At word text q) :
    Calls program 2 [.vec 0, .vec 1, .int p]
      ⟨[word.map .bool, text.map .bool], t⟩ fun v s =>
      s.steps ≤ t + n * perPlace text.length + 2 * (text.length + 16).log2 + 9 ∧
        ∃ r, v = .bool r ∧ (r = true ↔ ∃ q, At word text q) := by
  have h1 : longest p 16 (p + 16 : Nat) ≤ (text.length + 16).log2 :=
    longest_log (by omega) (by omega) (by omega)
  have h2 : shorter text.length (p + 16 : Nat) ≤ (text.length + 16).log2 :=
    shorter_log (by omega)
  have none (h : text.length < p + 16) : ¬ ∃ q, At word text q := fun ⟨q, hq⟩ =>
    hp q (by have := hq.1; omega) hq
  induction n generalizing p t with
  | zero =>
    enter
    rw [ite_eq_left (by omega)]
    exact ⟨by omega, by simpa using none (by omega)⟩
  | succ n ih =>
    have hr : (n + 1) * perPlace text.length = n * perPlace text.length +
      (16 * perValue text.length + 28 + 3 * (text.length + 16).log2) := Nat.succ_mul ..
    enter
    split
    · next h => exact ⟨by omega, by simpa using none h⟩
    · next h =>
      have h3 : longest p 1 (p + 1 : Nat) ≤ (text.length + 16).log2 :=
        longest_log (by omega) (by omega) (by omega)
      refine (compare_spec hw (p := p) (by omega) 16 0 _ rfl true).mono ?_
      rintro _ ⟨_, _⟩ ⟨rfl, h4, r, rfl, h5⟩
      have h5 : r = true ↔ At word text p := h5.trans
        ⟨fun h' => ⟨by omega, fun j => h'.2 j (Nat.zero_le j)⟩, fun h' => ⟨rfl, fun j _ => h'.2 j⟩⟩
      simp only at h4
      step
      split
      · next h6 =>
        have h6 : ¬ At word text p := by simpa [h6] using h5
        have hp' : ∀ q, q < p + 1 → ¬ At word text q := fun q hq => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
          · exact hp q hq
          · exact h6
        refine (ih (p + 1) _ (by omega) (by omega) hp'
          (longest_log (by omega) (by omega) (by omega)) (shorter_log (by omega)) (fun h ⟨q, hq⟩ => hp' q (by have := hq.1; omega) hq)).mono
          fun v s ⟨h7, h8⟩ => ⟨by omega, h8⟩
      · next h6 => exact ⟨by omega, by simpa using ⟨p, h5.mp (by simpa using h6)⟩⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (word text : List Bool) (hw : word.length = 16) :
    program.Answers (args word text) fun d n => Correct word text d ∧
      n ≤ text.length * perPlace text.length + 2 * (text.length + 16).log2 + 11 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_bools]
  enter
  exact (search_spec hw text.length 0 _ (by omega) (Nat.zero_le _) (by omega)).mono
    fun v s ⟨h1, r, h2, h3⟩ =>
      ⟨.bool r, h2, Data.says_bool (h3.trans (appears_iff text hw).symm), by omega⟩

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 1000 := sizedBy_sized WordAndText 1000

/-- The program's bound, as polynomials in the length of the text and a logarithm. -/
theorem bound (n : ℕ) : n * perPlace n + 2 * (n + 16).log2 + 11 =
    Lists.polyAt [11, 620] n + Lists.polyAt [2, 19] n * (1 * n + 16).log2 := by
  simp only [Lists.polyAt, perPlace, perValue, one_mul]; ring

/-- The program takes at most 828,456 steps on average. -/
theorem certificate : Certified problem program 828456 1 :=
  sizedBy.certify [11, 620] [2, 19] 1 16 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x.2.1.toList x.2.2.toList x.2.1.toList_length).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, by rw [x.2.2.toList_length, bound] at h2; exact h2⟩)
    (by decide +kernel)

end Submission
