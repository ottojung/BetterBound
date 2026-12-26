import BetterBound.Problems.Reach.Reference
import BetterBound.Problems.ThreeFriends.Task

/-!
# The reference program for `three-friends`

For each person it marks their friends, and then looks for a pair of friends who are both
marked. This file uses only Lean's core library.
-/

set_option linter.unusedSimpArgs false

namespace BetterBound.Problems.ThreeFriends

open Reach (Holds)

/-- The reference program. -/
def reference : Program := scheme! "
; mark the friends of a who have a larger number
(define (mark pairs a marked k)
  (if (< k (vector-length pairs))
      (let* ((pair (vector-ref pairs k)))
        (if (= (vector-ref pair 0) a)
            (vector-set! marked (vector-ref pair 1) #t))
        (mark pairs a marked (+ k 1)))))

; are two friends both marked?
(define (two? pairs marked k)
  (if (< k (vector-length pairs))
      (let* ((pair (vector-ref pairs k)))
        (if (if (vector-ref marked (vector-ref pair 0))
                (vector-ref marked (vector-ref pair 1))
                #f)
            #t
            (two? pairs marked (+ k 1))))
      #f))

; look for two friends of a who are friends, then go on with the next person
(define (look people pairs a found)
  (if (= a people)
      found
      (let* ((marked (make-vector people #f)))
        (mark pairs a marked 0)
        (look people pairs (+ a 1) (if (two? pairs marked 0) #t found)))))

(define (three-friends people pairs)
  (look people pairs 0 #f))"

/-! ## Marks -/

/-- Mark the second person of a pair if the first one is `a`. -/
def markOne (a : Nat) (s : List Bool) (p : Nat × Nat) : List Bool :=
  if p.1 = a then s.set p.2 true else s

def markAll (a : Nat) (pairs : Pairs) (s : List Bool) : List Bool := pairs.foldl (markOne a) s

theorem length_markOne (a s p) : (markOne a s p).length = s.length := by
  unfold markOne; split <;> simp

theorem length_markAll (a pairs s) : (markAll a pairs s).length = s.length := by
  induction pairs generalizing s with
  | nil => rfl
  | cons p ps ih => exact (ih _).trans (length_markOne a s p)

/-- Exactly the friends are marked. -/
theorem markAll_get {a : Nat} {pairs : Pairs} {s : List Bool} (h : ∀ p ∈ pairs, p.2 < s.length)
    (j : Nat) : (markAll a pairs s)[j]? = some true ↔ s[j]? = some true ∨ (a, j) ∈ pairs := by
  induction pairs generalizing s with
  | nil => simp [markAll]
  | cons p ps ih =>
    have hp := h p (by simp)
    rw [show markAll a (p :: ps) s = markAll a ps (markOne a s p) from rfl,
      ih (fun q hq => by rw [length_markOne]; exact h q (by simp [hq])), List.mem_cons, ← or_assoc]
    refine or_congr_left ?_
    obtain ⟨b, c⟩ := p
    simp only [markOne, Prod.mk.injEq]
    split
    · next e =>
      rw [List.getElem?_set]; split
      · next e' => simp only at hp; simp [e, e', hp]
      · next e' => simp [show ¬ j = c from fun h => e' h.symm]
    · next e => simp [show ¬ a = b from fun h => e h.symm]

/-- Both people of the pair are marked. -/
def both (s : List Bool) (p : Nat × Nat) : Bool := s.getD p.1 false && s.getD p.2 false

/-- A person `a` with two friends who are friends. -/
def Of (pairs : Pairs) (a : Nat) : Prop := ∃ b c, (a, b) ∈ pairs ∧ (a, c) ∈ pairs ∧ (b, c) ∈ pairs

theorem any_both {v : Nat} {pairs : Pairs} (hv : ∀ p ∈ pairs, p.1 < v ∧ p.2 < v) (a : Nat) :
    pairs.any (both (markAll a pairs (List.replicate v false))) = true ↔ Of pairs a := by
  have h (j : Nat) : (markAll a pairs (List.replicate v false)).getD j false = true ↔
      (a, j) ∈ pairs := by
    have := markAll_get (a := a) (s := List.replicate v false) (pairs := pairs)
      (fun p hp => by simpa using (hv p hp).2) j
    rw [List.getD_eq_getElem?_getD]
    rw [List.getElem?_replicate] at this
    rw [show (if j < v then some false else none) = some true ↔ False by split <;> simp, false_or]
      at this
    rw [← this]
    cases (markAll a pairs (List.replicate v false))[j]? <;> simp
  simp only [List.any_eq_true, both, Bool.and_eq_true, h, Of]
  exact ⟨fun ⟨(b, c), h1, h2, h3⟩ => ⟨b, c, h2, h3, h1⟩, fun ⟨b, c, h1, h2, h3⟩ => ⟨(b, c), h3, h1, h2⟩⟩

/-! ## The program does that -/

/-- What one pair costs in `mark` and in `two?`, with `v` people and `m` pairs. -/
def perMark (v m : Nat) : Nat := 28 + 2 * m.log2 + v.log2
def perLook (m : Nat) : Nat := 29 + 2 * m.log2

variable {H : Heap} {id v : Nat} {pairs : Pairs}

theorem mark_spec (hH : Holds H id pairs) (hv : ∀ p ∈ pairs, p.1 < v ∧ p.2 < v) (a : Nat)
    (n k t : Nat) (hk : k + n = pairs.length) (s : List Bool) (hs : s.length = v) :
    Calls reference 0 [.vec id, .int a, .vec H.length, .int k] ⟨H ++ [s.map .bool], t⟩ fun _ s' =>
      s'.heap = H ++ [(markAll a (pairs.drop k) s).map .bool] ∧
        s'.steps ≤ t + (n * perMark v pairs.length + (pairs.length.log2 + 7)) := by
  obtain ⟨cells, h1, h2, h3⟩ := hH
  have he : shorter k pairs.length ≤ pairs.length.log2 := shorter_log (by omega)
  induction n generalizing k t s with
  | zero =>
    enter [keep h1, h2]
    simp [show ¬ k < pairs.length by omega, markAll,
      List.drop_of_length_le (show pairs.length ≤ k by omega)]
    omega
  | succ n ih =>
    have hk' : k < pairs.length := by omega
    obtain ⟨i, h4, h5⟩ := h3 k hk'
    obtain ⟨hb, hc⟩ := hv _ (List.getElem_mem hk')
    have he1 : longest k 1 (k + 1 : Nat) ≤ pairs.length.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have he2 : shorter pairs[k].1 a ≤ v.log2 := shorter_log (by omega)
    have hm : (n + 1) * perMark v pairs.length =
        n * perMark v pairs.length + (28 + 2 * pairs.length.log2 + v.log2) := Nat.succ_mul ..
    enter [keep h1, h2, h4, keep h5, hk', hs, hc]
    have next (t' s1) (hl : s1 = markOne a s pairs[k])
        (ht : t' ≤ t + (28 + 2 * pairs.length.log2 + v.log2)) :
        Calls reference 0 [.vec id, .int a, .vec H.length, .int (k + 1 : Nat)]
          ⟨H ++ [s1.map .bool], t'⟩ fun _ s' =>
          s'.heap = H ++ [(markAll a (pairs.drop k) s).map .bool] ∧
            s'.steps ≤ t + ((n + 1) * perMark v pairs.length + (pairs.length.log2 + 7)) :=
      (ih (k + 1) t' (by omega) s1 (by rw [hl, length_markOne, hs])
        (shorter_log (by omega))).mono fun _ _ h =>
          ⟨by rw [h.1, List.drop_eq_getElem_cons hk', hl]; rfl, by omega⟩
    split
    · next hf =>
      rw [show (s.map Val.bool).set pairs[k].2 (.bool true) = (s.set pairs[k].2 true).map .bool by
        simp [List.map_set]]
      exact next _ _ (by simp [markOne, hf]) (by omega)
    · next hf => exact next _ _ (by simp [markOne, hf]) (by omega)

theorem two_spec (hH : Holds H id pairs) (hv : ∀ p ∈ pairs, p.1 < v ∧ p.2 < v) {M : Nat}
    {s : List Bool} (hs : s.length = v) (hM : H[M]? = some (s.map .bool)) (n k t : Nat)
    (hk : k + n = pairs.length) :
    Calls reference 1 [.vec id, .vec M, .int k] ⟨H, t⟩ fun r s' =>
      r = .bool ((pairs.drop k).any (both s)) ∧ s'.heap = H ∧
        s'.steps ≤ t + (n * perLook pairs.length + (pairs.length.log2 + 7)) := by
  obtain ⟨cells, h1, h2, h3⟩ := hH
  have he : shorter k pairs.length ≤ pairs.length.log2 := shorter_log (by omega)
  induction n generalizing k t with
  | zero =>
    enter [h1, h2]
    simp [show ¬ k < pairs.length by omega, List.drop_of_length_le (show pairs.length ≤ k by omega)]
    omega
  | succ n ih =>
    have hk' : k < pairs.length := by omega
    obtain ⟨i, h4, h5⟩ := h3 k hk'
    obtain ⟨hb, hc⟩ := hv _ (List.getElem_mem hk')
    have he1 : longest k 1 (k + 1 : Nat) ≤ pairs.length.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have hm : (n + 1) * perLook pairs.length =
        n * perLook pairs.length + (29 + 2 * pairs.length.log2) := Nat.succ_mul ..
    have c1 : (s.map Val.bool)[pairs[k].1]? = some (.bool s[pairs[k].1]) := by simp [hs, hb]
    have c2 : (s.map Val.bool)[pairs[k].2]? = some (.bool s[pairs[k].2]) := by simp [hs, hc]
    have hd : (pairs.drop k).any (both s) =
        ((s[pairs[k].1] && s[pairs[k].2]) || (pairs.drop (k + 1)).any (both s)) := by
      rw [List.drop_eq_getElem_cons hk', List.any_cons]; simp [both, hs, hb, hc]
    enter [h1, h2, h4, h5, hk', hM, c1, c2]
    rw [hd]
    have next (t' : Nat) (ht : t' ≤ t + (29 + 2 * pairs.length.log2)) :=
      (ih (k + 1) t' (by omega) (shorter_log (by omega))).mono (Q' := fun r s' =>
        r = .bool ((pairs.drop (k + 1)).any (both s)) ∧ s'.heap = H ∧
          s'.steps ≤ t + ((n + 1) * perLook pairs.length + (pairs.length.log2 + 7)))
        fun _ _ h => ⟨h.1, h.2.1, by omega⟩
    split
    · next h6 => refine (next _ ?_).mono fun _ _ h => ⟨by rw [h.1, h6]; simp, h.2⟩; omega
    · split
      · next h6 => refine (next _ ?_).mono fun _ _ h => ⟨by rw [h.1, h6]; simp, h.2⟩; omega
      · next h6 h7 => exact ⟨by simp at h6 h7; simp [h6, h7], by omega⟩

/-- What one person costs, with `v` people and `m` pairs. -/
def perPerson (v m : Nat) : Nat :=
  m * (perMark v m + perLook m) + v + 36 + 2 * v.log2 + 2 * m.log2

/-- Later vectors change nothing about the pairs. -/
theorem holds_append {H' : Heap} (hH : Holds H id pairs) : Holds (H ++ H') id pairs := by
  obtain ⟨cells, h1, h2, h3⟩ := hH
  exact ⟨cells, keep h1 _, h2, fun k h => by
    obtain ⟨i, h4, h5⟩ := h3 k h; exact ⟨i, h4, keep h5 _⟩⟩

theorem look_spec (hv : ∀ p ∈ pairs, p.1 < v ∧ p.2 < v) (n : Nat) :
    ∀ (H : Heap) (a t : Nat) (f : Bool),
    Holds H id pairs → a + n = v →
    Calls reference 2 [.int v, .vec id, .int a, .bool f] ⟨H, t⟩ fun r s =>
      (∃ b, r = .bool b ∧ (b = true ↔ f = true ∨ ∃ a', a ≤ a' ∧ a' < v ∧ Of pairs a')) ∧
        s.steps ≤ t + (n * perPerson v pairs.length + (v.log2 + 6)) := by
  induction n with
  | zero =>
    intro H a t f _ ha
    obtain rfl : a = v := by omega
    have he : shorter a a ≤ a.log2 := shorter_log (.inl (by omega))
    enter
    exact ⟨⟨.inl, fun h => h.elim (fun h => h) fun ⟨_, h1, h2, _⟩ => by omega⟩, by omega⟩
  | succ n ih =>
    intro H a t f hH ha
    have he : shorter a v ≤ v.log2 := shorter_log (.inl (by omega))
    have he1 : longest a 1 (a + 1 : Nat) ≤ v.log2 := longest_log (by omega) (by omega) (by omega)
    have hm : (n + 1) * perPerson v pairs.length = n * perPerson v pairs.length +
      (pairs.length * (perMark v pairs.length + perLook pairs.length) + v + 36 + 2 * v.log2 +
        2 * pairs.length.log2) := Nat.succ_mul ..
    rw [Nat.mul_add] at hm
    have hr : List.replicate v (Val.bool false) = (List.replicate v false).map .bool := by simp
    enter
    rw [ite_eq_right (by omega), hr]
    refine (mark_spec hH hv a pairs.length 0 _ (by omega) _ (by simp)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, h1⟩
    step
    refine (two_spec (holds_append hH) hv (by simp [length_markAll]) get_last pairs.length 0 _
      (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h2⟩
    have h3 := any_both hv a
    simp only [List.drop_zero] at h1 h2 ⊢
    have next (g : Bool) (t' : Nat) (hg : g = true ↔ f = true ∨ Of pairs a)
        (ht : t' ≤ t + (pairs.length * perMark v pairs.length + pairs.length * perLook pairs.length +
          v + 36 + 2 * v.log2 + 2 * pairs.length.log2)) := (ih _ (a + 1) t' g (holds_append hH (H' :=
        [(markAll a pairs (List.replicate v false)).map .bool])) (by omega)).mono (Q' := fun r s =>
      (∃ b, r = .bool b ∧ (b = true ↔ f = true ∨ ∃ a', a ≤ a' ∧ a' < v ∧ Of pairs a')) ∧
        s.steps ≤ t + ((n + 1) * perPerson v pairs.length + (v.log2 + 6)))
        fun _ _ ⟨⟨b, h4, h5⟩, h6⟩ => ⟨⟨b, h4, by
          rw [h5, hg, or_assoc]
          refine or_congr_right ⟨?_, ?_⟩
          · rintro (h | ⟨a', h7, h8⟩)
            · exact ⟨a, Nat.le_refl _, by omega, h⟩
            · exact ⟨a', by omega, h8⟩
          · rintro ⟨a', h7, h8⟩
            rcases Nat.lt_or_eq_of_le h7 with h7 | rfl
            · exact .inr ⟨a', h7, h8⟩
            · exact .inl h8.2⟩, by omega⟩
    step
    split
    · next h7 => rw [h7] at h3; exact next f _ (by simp at h3; simp [h3]) (by omega)
    · next h7 => exact next true _ (by simpa using .inr (h3.mp (by simpa using h7))) (by omega)

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (v : Nat) (pairs : Pairs) (hv : ∀ p ∈ pairs, p.1 < v ∧ p.2 < v) :
    reference.Answers (args v pairs) fun d n => Correct pairs d ∧
      n ≤ v * perPerson v pairs.length + v.log2 + 8 := by
  obtain ⟨-, hs⟩ := (pairsData pairs).put_spec []
  obtain ⟨id, h1, hH⟩ := Reach.holds_of_shows (roads := pairs) hs
  simp only [Program.Answers, args, putAll, Data.put, h1]
  generalize ((pairsData pairs).put []).2 = H at hH
  show Calls reference 3 _ _ _
  enter
  refine (look_spec hv v H 0 _ false hH (by omega)).mono ?_
  rintro _ s ⟨⟨b, rfl, h2⟩, h3⟩
  refine ⟨.bool b, rfl, Data.says_bool (h2.trans ?_), by omega⟩
  simp only [Bool.false_eq_true, false_or, Nat.zero_le, true_and]
  exact ⟨fun ⟨a, _, b, c, h⟩ => ⟨a, b, c, h⟩, fun ⟨a, b, c, h⟩ => ⟨a, (hv _ h.1).1, b, c, h⟩⟩

end BetterBound.Problems.ThreeFriends
