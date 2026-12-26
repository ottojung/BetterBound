import BetterBound.Reader
import BetterBound.Rules
import BetterBound.Problems.BinaryDigits
import BetterBound.Problems.ThreeSat.Task

/-!
# The reference program for `three-sat`

It tries all 4,096 choices of values for the 12 unknowns. For each choice it goes through
the conditions and stops at the first one that is not met. This file uses only Lean's core
library.
-/

namespace BetterBound.Problems.ThreeSat

/-- The reference program. -/
def reference : Program := scheme! "
; does the statement hold? place 0 of the choice is the value of unknown 1, and so on
(define (holds? statement choice)
  (if (< 0 statement)
      (vector-ref choice (- statement 1))
      (if (vector-ref choice (- -1 statement)) #f #t)))

; does one of the three statements of the condition hold?
(define (met? condition choice)
  (if (holds? (vector-ref condition 0) choice)
      #t
      (if (holds? (vector-ref condition 1) choice)
          #t
          (holds? (vector-ref condition 2) choice))))

; are the conditions from place i on all met?
(define (all-met? conditions i choice)
  (if (= i (vector-length conditions))
      #t
      (if (met? (vector-ref conditions i) choice)
          (all-met? conditions (+ i 1) choice)
          #f)))

; the numbers from 4096 to 8191 have 13 binary digits, and the first 12 of them make up
; every choice once
(define (try conditions number)
  (if (= number 8192)
      #f
      (if (all-met? conditions 0 (number->vector number))
          #t
          (try conditions (+ number 1)))))

(define (three-sat conditions)
  (try conditions 4096))"

/-! ## Choices -/

/-- Whether a statement holds for a choice, in which place 0 is the value of unknown 1. -/
def holds (l : List Bool) (s : Int) : Bool := l.getD (s.natAbs - 1) false == decide (0 < s)

def met (l : List Bool) (c : Condition) : Bool := holds l c.1 || holds l c.2.1 || holds l c.2.2

/-- A statement about one of the 12 unknowns. -/
def Valid (s : Int) : Prop := 1 ≤ s.natAbs ∧ s.natAbs ≤ 12

/-- Every condition is about the 12 unknowns. -/
def AllValid (cs : List Condition) : Prop := ∀ c ∈ cs, Valid c.1 ∧ Valid c.2.1 ∧ Valid c.2.2

/-- The numbers from 4096 to 8191 give every choice. -/
theorem satisfiable_iff {cs : List Condition} (hc : AllValid cs) :
    Satisfiable cs ↔ ∃ k, 4096 ≤ k ∧ k < 8192 ∧ cs.all (met (toBits k)) = true := by
  constructor
  · rintro ⟨a, h⟩
    let l := (List.range 12).map fun v => a (v + 1)
    have hl : l.length = 12 := by simp [l]
    obtain ⟨hd, -⟩ := toBits_ofBits l
    have h1 := ofBits_lt (l ++ [true])
    have h2 : ¬ ofBits (l ++ [true]) < 2 ^ 12 := fun h => by
      have := length_toBits_le h; rw [hd] at this; simp [hl] at this
    have hs : ∀ s, Valid s → Holds a s → holds (l ++ [true]) s = true := fun s ⟨h3, h4⟩ h5 => by
      have : (l ++ [true]).getD (s.natAbs - 1) false = a s.natAbs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        simp [l, show s.natAbs - 1 < 12 by omega, show s.natAbs - 1 + 1 = s.natAbs by omega]
      rw [holds, this, h5]; simp
    refine ⟨ofBits (l ++ [true]), by omega, by simpa [hl] using h1,
      List.all_eq_true.mpr fun c hm => ?_⟩
    obtain ⟨v1, v2, v3⟩ := hc c hm
    rw [hd]; simp only [met, Bool.or_eq_true]
    rcases h c hm with h | h | h
    · exact .inl (.inl (hs _ v1 h))
    · exact .inl (.inr (hs _ v2 h))
    · exact .inr (hs _ v3 h)
  · rintro ⟨k, -, -, h⟩
    refine ⟨fun v => (toBits k).getD (v - 1) false, fun c hm => ?_⟩
    simpa [met, holds, Met, Holds, or_assoc] using List.all_eq_true.mp h c hm

/-! ## What it costs -/

/-- How many statements of a condition the program looks at. -/
def looks (l : List Bool) (c : Condition) : Nat :=
  if holds l c.1 then 1 else if holds l c.2.1 then 2 else 3

/-- What looking at a condition costs. `d` is the logarithm of the number of conditions. -/
def perCondition (d : Nat) (l : List Bool) (c : Condition) : Nat := 19 + 2 * d + 20 * looks l c

/-- What going through the conditions costs, up to the first one that is not met. -/
def perChoice (d : Nat) (l : List Bool) : List Condition → Nat
  | [] => 0
  | c :: cs => perCondition d l c + if met l c then perChoice d l cs else 0

/-- What the numbers from `k` on cost if there are `n` left. -/
def total (d : Nat) (cs : List Condition) (k n : Nat) : Nat :=
  ((List.range' k n).map fun k => perChoice d (toBits k) cs + (59 + d)).sum

/-! ## The program does that -/

/-- In the heap `H`, vector `id` holds the conditions. -/
def Has (H : Heap) (id : Nat) (cs : List Condition) : Prop :=
  ∃ cells, H[id]? = some cells ∧ cells.length = cs.length ∧
    ∀ (k : Nat) (h : k < cs.length), ∃ i, cells[k]? = some (.vec i) ∧
      H[i]? = some [.int cs[k].1, .int cs[k].2.1, .int cs[k].2.2]

theorem Has.keep {H : Heap} {id : Nat} {cs : List Condition} (h : Has H id cs) (H' : Heap) :
    Has (H ++ H') id cs := by
  obtain ⟨cells, h1, h2, h3⟩ := h
  exact ⟨cells, BetterBound.keep h1 _, h2, fun k hk =>
    let ⟨i, h4, h5⟩ := h3 k hk; ⟨i, h4, BetterBound.keep h5 _⟩⟩

theorem has_of_shows {H : Heap} {v : Val} {cs} (h : Shows H v (conditionsData cs)) :
    ∃ id, v = .vec id ∧ Has H id cs := by
  simp only [conditionsData, Shows] at h
  obtain ⟨id, cells, h1, h2, h3⟩ := h
  refine ⟨id, h1, cells, h2, by simpa using h3.length, fun k hk => ?_⟩
  obtain ⟨v, h4, h5⟩ := h3.get (i := k)
    (d := .vec [.int cs[k].1, .int cs[k].2.1, .int cs[k].2.2]) (by simp [hk])
  simp only [Shows, ShowsAll] at h5
  obtain ⟨i, c, rfl, h6, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := h5
  exact ⟨i, h4, h6⟩

section
variable {H : Heap} {ch : Nat} {l : List Bool}
  (hl : H[ch]? = some (l.map .bool)) (h12 : 12 ≤ l.length)
include hl h12

theorem holds_spec (s : Int) (hs : Valid s) (t : Nat) :
    Calls reference 0 [.int s, .vec ch] ⟨H, t⟩ fun v u =>
      v = .bool (holds l s) ∧ u.heap = H ∧ u.steps ≤ t + 14 := by
  obtain ⟨h1, h2⟩ := hs
  have hi : s.natAbs - 1 < l.length := by omega
  have hc : (l.map Val.bool)[s.natAbs - 1]? = some (.bool l[s.natAbs - 1]) := by simp [hi]
  have h3 : longest s 1 (s - 1) ≤ 3 := longest_le (by omega) (by omega) (by omega)
  have h4 : longest (-1) s (-1 - s) ≤ 3 := longest_le (by omega) (by omega) (by omega)
  enter
  split
  · next h =>
    refine ⟨by omega, _, hl, ?_⟩
    rw [show (s - 1).toNat = s.natAbs - 1 by omega, hc]
    step
    simp [holds, h, hi]; omega
  · next h =>
    refine ⟨by omega, _, hl, ?_⟩
    rw [show (-1 - s).toNat = s.natAbs - 1 by omega, hc]
    step
    split <;> next h5 => simp [holds, h, hi] at h5 ⊢; simp [h5]; omega

theorem met_spec {id : Nat} {c : Condition} (hc : H[id]? = some [.int c.1, .int c.2.1, .int c.2.2])
    (hv : Valid c.1 ∧ Valid c.2.1 ∧ Valid c.2.2) (t : Nat) :
    Calls reference 1 [.vec id, .vec ch] ⟨H, t⟩ fun v u =>
      v = .bool (met l c) ∧ u.heap = H ∧ u.steps ≤ t + 20 * looks l c := by
  enter [hc]
  refine (holds_spec hl h12 _ hv.1 _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, rfl, h1⟩
  simp only at h1
  step
  split
  · next e1 =>
    step [hc]
    refine (holds_spec hl h12 _ hv.2.1 _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h2⟩
    simp only at h2
    step
    split
    · next e2 =>
      step [hc]
      refine (holds_spec hl h12 _ hv.2.2 _).mono ?_
      rintro _ ⟨_, _⟩ ⟨rfl, rfl, h3⟩
      simp only at h3
      simp [met, looks, e1, e2]; omega
    · next e2 => simp [met, looks, e1, e2]; omega
  · next e1 => simp [met, looks, e1]; omega

theorem all_met_spec {id : Nat} {cs : List Condition} (hH : Has H id cs) (hc : AllValid cs)
    (n i t : Nat) (hn : i + n = cs.length) :
    Calls reference 2 [.vec id, .int i, .vec ch] ⟨H, t⟩ fun v u =>
      v = .bool ((cs.drop i).all (met l)) ∧ u.heap = H ∧
        u.steps ≤ t + perChoice cs.length.log2 l (cs.drop i) + cs.length.log2 + 7 := by
  obtain ⟨cells, h1, h2, h3⟩ := hH
  have he : shorter i cs.length ≤ cs.length.log2 := shorter_log (by omega)
  induction n generalizing i t with
  | zero =>
    enter [h1, h2]
    simp [show i = cs.length by omega, perChoice] at he ⊢; omega
  | succ n ih =>
    have hi : i < cs.length := by omega
    obtain ⟨j, h4, h5⟩ := h3 i hi
    have h6 : longest i 1 (i + 1 : Nat) ≤ cs.length.log2 :=
      longest_log (by omega) (by omega) (by omega)
    rw [List.drop_eq_getElem_cons hi, perChoice, List.all_cons]
    enter [h1, h2, h4]
    rw [ite_eq_right (by omega)]
    refine (met_spec hl h12 h5 (hc _ (List.getElem_mem hi)) _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h7⟩
    simp only at h7
    step
    split
    · next h8 =>
      simp [h8, perCondition]; omega
    · next h8 =>
      have h8 : met l cs[i] = true := by simpa using h8
      refine (ih (i + 1) _ (by omega) (shorter_log (by omega))).mono fun v u ⟨h9, h10, h11⟩ =>
        ⟨by rw [h9, h8, Bool.true_and], h10, ?_⟩
      simp only [perCondition, h8, ite_true]; omega
end

theorem try_spec {id : Nat} {cs : List Condition} (hc : AllValid cs) (n k t : Nat)
    (hn : k + n = 8192) (hk : 4096 ≤ k) (H : Heap) (hH : Has H id cs) :
    Calls reference 3 [.vec id, .int k] ⟨H, t⟩ fun v u =>
      u.steps ≤ t + total cs.length.log2 cs k n + 17 ∧
        ∃ r, v = .bool r ∧
          (r = true ↔ ∃ j, k ≤ j ∧ j < 8192 ∧ cs.all (met (toBits j)) = true) := by
  induction n generalizing k t H with
  | zero =>
    have h1 : shorter k 8192 ≤ 13 := shorter_le (by omega)
    enter
    rw [ite_eq_left (by omega)]
    exact ⟨by omega, by simp; omega⟩
  | succ n ih =>
    have h1 : shorter k 8192 ≤ 12 := shorter_le (by omega)
    have h2 : longest k 1 (k + 1 : Nat) ≤ 13 := longest_le (by omega) (by omega) (by omega)
    have h3 : (toBits k).length ≤ 13 := length_toBits_le (by omega)
    have h4 : 12 ≤ (toBits k).length := by
      have := ofBits_lt (toBits k); rw [ofBits_toBits] at this
      exact Nat.le_of_not_lt fun h => by
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show (toBits k).length ≤ 11 by omega)
        omega
    have hr : total cs.length.log2 cs k (n + 1) = perChoice cs.length.log2 (toBits k) cs +
        (59 + cs.length.log2) + total cs.length.log2 cs (k + 1) n := by
      simp [total, List.range'_succ]
    enter
    rw [ite_eq_right (by omega)]
    refine (all_met_spec get_last h4 (hH.keep _) hc cs.length 0 _ (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h5⟩
    simp only [List.drop_zero] at h5 ⊢
    step
    split
    · next h6 =>
      refine (ih (k + 1) _ (by omega) (by omega) _ (hH.keep _)).mono
        fun v u ⟨h7, r, h8, h9⟩ => ⟨by omega, r, h8, h9.trans ?_⟩
      refine ⟨fun ⟨j, h10, h11⟩ => ⟨j, by omega, h11⟩, fun ⟨j, h10, h11, h12⟩ => ⟨j, ?_, h11, h12⟩⟩
      rcases Nat.eq_or_lt_of_le h10 with rfl | h
      · rw [h6] at h12; cases h12
      · exact h
    · next h6 =>
      have h6 : ∃ j, k ≤ j ∧ j < 8192 ∧ cs.all (met (toBits j)) = true :=
        ⟨k, Nat.le_refl k, by omega, by simpa using h6⟩
      exact ⟨by omega, by simpa using h6⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (cs : List Condition) (hc : AllValid cs) :
    reference.Answers (args cs) fun d n =>
      Correct cs d ∧ n ≤ total cs.length.log2 cs 4096 4096 + 18 := by
  obtain ⟨-, hs⟩ := (conditionsData cs).put_spec []
  obtain ⟨id, h1, hH⟩ := has_of_shows hs
  simp only [Program.Answers, args, putAll, h1]
  generalize ((conditionsData cs).put []).2 = H at hH
  show Calls reference 4 _ _ _
  enter
  exact (try_spec hc 4096 4096 _ rfl (Nat.le_refl _) H hH).mono fun v u ⟨h2, r, h3, h4⟩ =>
    ⟨.bool r, h3, Data.says_bool (h4.trans (satisfiable_iff hc).symm), by omega⟩

end BetterBound.Problems.ThreeSat
