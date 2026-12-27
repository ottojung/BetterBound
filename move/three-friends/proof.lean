import BetterBound.Problems.ThreeFriends
import BetterBound.Problems.Reach.Task
import BetterBound.Certify

/-! # The starting program for `three-friends`

For each person it marks their friends, and then looks for a pair of friends who are both
marked.
-/

set_option linter.unusedSimpArgs false
open BetterBound BetterBound.Problems

namespace Submission

/-! ## The procedures of `reach`, which this program starts with -/

namespace Reach

open BetterBound.Problems.Reach

section

/-- The program. -/
def reference : Program := scheme! "
; follow every road once: whoever can be in its first town can be in its second
(define (follow roads seen k)
  (if (< k (vector-length roads))
      (let* ((road (vector-ref roads k)))
        (if (vector-ref seen (vector-ref road 0))
            (vector-set! seen (vector-ref road 1) #t))
        (follow roads seen (+ k 1)))))

(define (rounds roads seen left)
  (if (< 0 left)
      (begin
        (follow roads seen 0)
        (rounds roads seen (- left 1)))))

(define (reach towns roads)
  (let* ((seen (make-vector towns #f)))
    (vector-set! seen 0 #t)
    (rounds roads seen towns)
    (vector-ref seen (- towns 1))))"

/-! ## Rounds on lists -/

/-- One look at a road. -/
def look (s : List Bool) (r : Nat × Nat) : List Bool :=
  if s[r.1]? = some true then s.set r.2 true else s

/-- One round over all roads. -/
def round (roads : Roads) (s : List Bool) : List Bool := roads.foldl look s

def rounds (roads : Roads) : Nat → List Bool → List Bool
  | 0, s => s
  | k + 1, s => rounds roads k (round roads s)

/-- Every town marked in `a` is marked in `b`, which has as many towns. -/
def Grows (a b : List Bool) : Prop := a.length = b.length ∧ ∀ j : Nat, a[j]? = some true → b[j]? = some true

theorem Grows.trans {a b c} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c :=
  ⟨h₁.1.trans h₂.1, fun j h => h₂.2 j (h₁.2 j h)⟩

theorem grows_look (s r) : Grows s (look s r) := by
  unfold look; split
  · refine ⟨by simp, fun j h => ?_⟩
    have := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.getElem?_set]; split <;> simp_all
  · exact ⟨rfl, fun _ h => h⟩

theorem grows_round (roads s) : Grows s (round roads s) := by
  induction roads generalizing s with
  | nil => exact ⟨rfl, fun _ h => h⟩
  | cons r rs ih => exact (grows_look s r).trans (ih _)

/-- A round follows every road out of a town that was marked before it. -/
theorem round_follows {roads : Roads} {s : List Bool} {a b : Nat} (h : (a, b) ∈ roads)
    (ha : s[a]? = some true) (hb : b < s.length) : (round roads s)[b]? = some true := by
  induction roads generalizing s with
  | nil => simp at h
  | cons r rs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · refine (grows_round rs _).2 b ?_
      simp [look, ha, hb]
    · exact ih h ((grows_look s r).2 a ha) (by rw [← (grows_look s r).1]; exact hb)

/-- A drive and one more road. -/
theorem drive_snoc {roads a b c} (h : Drive roads a b) (hr : (b, c) ∈ roads) : Drive roads a c := by
  induction h with
  | here => exact .road hr (.here _)
  | road h₁ _ ih => exact .road h₁ (ih hr)

theorem rounds_length (roads k s) : (rounds roads k s).length = s.length := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [rounds, ih, ← (grows_round roads s).1]

/-- Only towns that can be reached are marked. -/
theorem sound_round {roads all : Roads} (hsub : ∀ r ∈ roads, r ∈ all) {s : List Bool}
    (h : ∀ j : Nat, s[j]? = some true → Drive all 0 j) :
    ∀ j : Nat, (round roads s)[j]? = some true → Drive all 0 j := by
  induction roads generalizing s with
  | nil => exact h
  | cons r rs ih =>
    refine ih (fun r hr => hsub r (by simp [hr])) (fun j hj => ?_)
    unfold look at hj; split at hj
    · next hr =>
      rw [List.getElem?_set] at hj; split at hj
      · next e => subst e; exact drive_snoc (h _ hr) (hsub r (by simp))
      · exact h j hj
    · exact h j hj

/-- Marking more towns raises their number, unless nothing changed. -/
theorem count_lt : ∀ {a b : List Bool}, Grows a b → a ≠ b → a.count true < b.count true
  | [], [], _, h => absurd rfl h
  | [], _ :: _, h, _ => by simp [Grows] at h
  | _ :: _, [], h, _ => by simp [Grows] at h
  | x :: a, y :: b, h, hne => by
    have h0 : x = true → y = true := fun hx => by simpa using h.2 0 (by simp [hx])
    have ht : Grows a b := ⟨by simpa using h.1, fun j hj => by simpa using h.2 (j + 1) (by simpa using hj)⟩
    by_cases hab : a = b
    · subst hab; cases x <;> cases y <;> simp_all
    · have := count_lt ht hab
      cases x <;> cases y <;> simp_all <;> omega

/-- After enough rounds, another round changes nothing. -/
theorem rounds_fixed (roads : Roads) (k : Nat) (s : List Bool) (h : s.length < k + s.count true) :
    round roads (rounds roads k s) = rounds roads k s := by
  induction k generalizing s with
  | zero => exact absurd h (by have := List.count_le_length (a := true) (l := s); omega)
  | succ k ih =>
    by_cases hs : s = round roads s
    · have : ∀ k, rounds roads k s = s := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [rounds, ← hs, ih]
      rw [this]; exact hs.symm
    · refine ih _ ?_
      have := count_lt (grows_round roads s) hs
      have := (grows_round roads s).1
      omega

theorem rounds_right {roads : Roads} {v : Nat} (hv : 0 < v) (hr : ∀ r ∈ roads, r.1 < v ∧ r.2 < v)
    (j : Nat) (_ : j < v) :
    (rounds roads v ((List.replicate v false).set 0 true))[j]? = some true ↔ Drive roads 0 j := by
  generalize hs : (List.replicate v false).set 0 true = s
  have hl : s.length = v := by simp [← hs]
  have h0 : s[0]? = some true := by simp [← hs, hv]
  have grow : ∀ k s, Grows s (rounds roads k s) := fun k => by
    induction k with
    | zero => exact fun s => ⟨rfl, fun _ h => h⟩
    | succ k ih => exact fun s => (grows_round roads s).trans (ih _)
  constructor
  · have : ∀ k s, (∀ j : Nat, s[j]? = some true → Drive roads 0 j) →
        ∀ j : Nat, (rounds roads k s)[j]? = some true → Drive roads 0 j := fun k => by
      induction k with
      | zero => exact fun s h => h
      | succ k ih => exact fun s h => ih _ (sound_round (fun _ h => h) h)
    refine this v s (fun j hj => ?_) j
    rw [← hs, List.getElem?_set] at hj; split at hj
    · next e => subst e; exact .here 0
    · rw [List.getElem?_replicate] at hj; split at hj <;> simp at hj
  · have hf := rounds_fixed roads v s (by
      have : 0 < s.count true := List.count_pos_iff.mpr (List.mem_of_getElem? h0)
      omega)
    have : ∀ {a b}, Drive roads a b → (rounds roads v s)[a]? = some true →
        (rounds roads v s)[b]? = some true := fun h => by
      induction h with
      | here => exact id
      | road h _ ih =>
        intro ha; refine ih ?_
        rw [← hf]; exact round_follows h ha (by rw [← (grow v s).1, hl]; exact (hr _ h).2)
    exact fun h => this h ((grow v s).2 0 h0)

/-! ## The program does that -/

/-- In the heap `H`, vector `id` holds the roads. -/
def Holds (H : Heap) (id : Nat) (roads : Roads) : Prop :=
  ∃ cells, H[id]? = some cells ∧ cells.length = roads.length ∧
    ∀ (k : Nat) (h : k < roads.length), ∃ i, cells[k]? = some (.vec i) ∧
      H[i]? = some [.int roads[k].1, .int roads[k].2]

theorem holds_of_shows {H : Heap} {v : Val} {roads} (h : Shows H v (roadsData roads)) :
    ∃ id, v = .vec id ∧ Holds H id roads := by
  simp only [roadsData, Shows] at h
  obtain ⟨id, cells, h1, h2, h3⟩ := h
  refine ⟨id, h1, cells, h2, by simpa using h3.length, fun k hk => ?_⟩
  obtain ⟨v, h4, h5⟩ := h3.get (i := k) (d := .vec [.int roads[k].1, .int roads[k].2]) (by simp [hk])
  simp only [Shows, ShowsAll] at h5
  obtain ⟨i, c, rfl, h6, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := h5
  exact ⟨i, h4, h6⟩

variable {H : Heap} {id : Nat} {roads : Roads} (hH : Holds H id roads)
include hH

/-- What one road costs in a round over `m` roads. -/
def perRoad (m : Nat) : Nat := 27 + 2 * m.log2

/-- What one round costs, with `v` towns and `m` roads. -/
def perRound (v m : Nat) : Nat := m * perRoad m + 18 + m.log2 + v.log2

theorem follow_spec (v : Nat) (hr : ∀ r ∈ roads, r.1 < v ∧ r.2 < v)
    (n k t : Nat) (hk : k + n = roads.length) (seen : List Bool) (hs : seen.length = v) :
    Calls reference 0 [.vec id, .vec H.length, .int k] ⟨H ++ [seen.map .bool], t⟩ fun _ s =>
      s.heap = H ++ [(round (roads.drop k) seen).map .bool] ∧ s.steps ≤ t + n * perRoad roads.length + roads.length.log2 + 7 := by
  obtain ⟨cells, h1, h2, h3⟩ := hH
  have he : shorter k roads.length ≤ roads.length.log2 := shorter_log (by omega)
  induction n generalizing k t seen with
  | zero =>
    enter [keep h1, h2]
    simp [show ¬ k < roads.length by omega, round,
      List.drop_of_length_le (show roads.length ≤ k by omega)]
    omega
  | succ n ih =>
    have hk' : k < roads.length := by omega
    obtain ⟨i, h4, h5⟩ := h3 k hk'
    obtain ⟨ha, hb⟩ := hr _ (List.getElem_mem hk')
    have he1 : longest k 1 (k + 1 : Nat) ≤ roads.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hm : (n + 1) * perRoad roads.length =
        n * perRoad roads.length + (27 + 2 * roads.length.log2) := Nat.succ_mul ..
    have hc : (seen.map Val.bool)[roads[k].1]? = some (.bool seen[roads[k].1]) := by simp [hs, ha]
    enter [keep h1, h2, h4, keep h5, hk', hc, hs, hb]
    have next (t' seen') (hl : seen' = look seen roads[k]) (ht : t' ≤ t + 27 + 2 * roads.length.log2) :
        Calls reference 0 [.vec id, .vec H.length, .int (k + 1 : Nat)]
          ⟨H ++ [seen'.map .bool], t'⟩ fun _ s =>
          s.heap = H ++ [(round (roads.drop k) seen).map .bool] ∧
            s.steps ≤ t + ((n + 1) * perRoad roads.length + (roads.length.log2 + 7)) :=
      (ih (k + 1) t' (by omega) seen' (by rw [hl, ← (grows_look _ _).1, hs])
        (shorter_log (by omega))).mono fun v s h =>
          ⟨by rw [h.1, List.drop_eq_getElem_cons hk', hl]; rfl, by omega⟩
    split
    · next hf => exact next _ _ (by simp [look, hs, ha, hf]) (by omega)
    · next hf =>
      rw [show (seen.map Val.bool).set roads[k].2 (.bool true) =
        (seen.set roads[k].2 true).map .bool by simp [List.map_set]]
      exact next _ _ (by simp [look, hs, ha, hf]) (by omega)

theorem rounds_spec (v : Nat) (hr : ∀ r ∈ roads, r.1 < v ∧ r.2 < v)
    (n t : Nat) (hn : n ≤ v) (seen : List Bool) (hs : seen.length = v) :
    Calls reference 1 [.vec id, .vec H.length, .int n] ⟨H ++ [seen.map .bool], t⟩ fun _ s =>
      s.heap = H ++ [(rounds roads n seen).map .bool] ∧
        s.steps ≤ t + n * perRound v roads.length + 4 := by
  induction n generalizing t seen with
  | zero =>
    enter; simp [rounds]
  | succ n ih =>
    have h2 : longest (n + 1 : Nat) 1 n ≤ v.log2 := longest_log (by omega) (by omega) (by omega)
    have hm : (n + 1) * perRound v roads.length = n * perRound v roads.length +
      (roads.length * perRoad roads.length + 18 + roads.length.log2 + v.log2) := Nat.succ_mul ..
    enter
    rw [ite_eq_left (by omega)]
    refine (follow_spec hH v hr roads.length 0 _ (by omega) seen hs).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, h⟩
    step
    refine (ih _ (by omega) _ (by rw [← (grows_round _ _).1, hs])).mono fun _ s ⟨h1, h2⟩ => ⟨h1, ?_⟩
    simp only at h; omega
omit hH

/-- `reference` says whether you can drive from the first town to the last. -/
theorem spec (v : Nat) (roads : Roads) (hv : 0 < v) (hr : ∀ r ∈ roads, r.1 < v ∧ r.2 < v) :
    reference.Answers (args v roads) fun d n =>
      Correct v roads d ∧
        n ≤ v * perRound v roads.length + v + v.log2 + 16 := by
  obtain ⟨-, hs⟩ := (roadsData roads).put_spec []
  obtain ⟨id, h1, hH⟩ := holds_of_shows hs
  simp only [Program.Answers, args, putAll, Data.put, h1]
  generalize ((roadsData roads).put []).2 = H at hH
  show Calls reference 2 _ _ _
  have hm : (List.replicate v (Val.bool false)).set 0 (.bool true) =
      ((List.replicate v false).set 0 true).map .bool := by simp [List.map_set]
  enter
  refine ⟨by simpa using hv, ?_⟩
  rw [hm]
  refine (rounds_spec hH v hr v _ (Nat.le_refl _) _ (by simp)).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, h⟩
  have hl := rounds_length roads v ((List.replicate v false).set 0 true)
  have hi : v - 1 < (rounds roads v ((List.replicate v false).set 0 true)).length := by
    rw [hl]; simp; omega
  have hr := rounds_right hv hr (v - 1) (by omega)
  simp only [List.getElem?_eq_getElem hi, Option.some.injEq] at hr
  refine ⟨by omega, _, get_last, .bool _, ?_, .bool _, rfl, Data.says_bool hr, ?_⟩
  · rw [show ((v : Int) - 1).toNat = v - 1 by omega]; simp [hi]
  · have h1 : longest v 1 (v - 1) ≤ v.log2 := longest_log (by omega) (by omega) (by omega)
    simp only at h ⊢; omega

end

end Reach

open BetterBound.Problems.ThreeFriends

section

open Submission.Reach (Holds)

def program : Program := scheme_file! "program.scm"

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
    Calls program 0 [.vec id, .int a, .vec H.length, .int k] ⟨H ++ [s.map .bool], t⟩ fun _ s' =>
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
        Calls program 0 [.vec id, .int a, .vec H.length, .int (k + 1 : Nat)]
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
    Calls program 1 [.vec id, .vec M, .int k] ⟨H, t⟩ fun r s' =>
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
    Calls program 2 [.int v, .vec id, .int a, .bool f] ⟨H, t⟩ fun r s =>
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
    program.Answers (args v pairs) fun d n => Correct pairs d ∧
      n ≤ v * perPerson v pairs.length + v.log2 + 8 := by
  obtain ⟨-, hs⟩ := (pairsData pairs).put_spec []
  obtain ⟨id, h1, hH⟩ := Reach.holds_of_shows (roads := pairs) hs
  simp only [Program.Answers, args, putAll, Data.put, h1]
  generalize ((pairsData pairs).put []).2 = H at hH
  show Calls program 3 _ _ _
  enter
  refine (look_spec hv v H 0 _ false hH (by omega)).mono ?_
  rintro _ s ⟨⟨b, rfl, h2⟩, h3⟩
  refine ⟨.bool b, rfl, Data.says_bool (h2.trans ?_), by omega⟩
  simp only [Bool.false_eq_true, false_or, Nat.zero_le, true_and]
  exact ⟨fun ⟨a, _, b, c, h⟩ => ⟨a, b, c, h⟩, fun ⟨a, b, c, h⟩ => ⟨a, (hv _ h.1).1, b, c, h⟩⟩

end

theorem pairs_in {v : ℕ} (g : Group v) : ∀ p ∈ pairsOf g, p.1 < v ∧ p.2 < v := by
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  exact ⟨q.1.isLt, q.2.isLt⟩

/-! ## The average number of pairs -/

/-- One group in eight has a given pair of friends. -/
theorem card_friends {v : ℕ} (a b : Fin v) :
    8 * ∑ g : Group v, (if g a b = 0 then 1 else 0) = Fintype.card (Group v) := by
  have h : ∀ j : Fin 8, ∑ g : Group v, (if g a b = j then 1 else 0) =
      ∑ g : Group v, (if g a b = 0 then 1 else 0) := fun j =>
    Fintype.sum_equiv (Equiv.subRight (Pi.single a (Pi.single b j))) _ _ fun g => by
      simp [sub_eq_zero]
  calc _ = ∑ j : Fin 8, ∑ g : Group v, (if g a b = j then 1 else 0) := by simp [h]
    _ = ∑ g : Group v, ∑ j : Fin 8, (if g a b = j then 1 else 0) := Finset.sum_comm
    _ = _ := by simp

theorem sum_friends {v : ℕ} (l : List (Fin v × Fin v)) :
    8 * ∑ g : Group v, (l.filter fun p => g p.1 p.2 = 0).length =
      Fintype.card (Group v) * l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have : ∀ g : Group v, ((p :: l).filter fun p => g p.1 p.2 = 0).length =
        (l.filter fun p => g p.1 p.2 = 0).length + if g p.1 p.2 = 0 then 1 else 0 := fun g => by
      rw [List.filter_cons]; split_ifs <;> simp_all
    simp only [this, Finset.sum_add_distrib, mul_add, ih, card_friends, List.length_cons, mul_one]

theorem length_twos (v : ℕ) : 2 * (twos v).length + v = v * v := by
  have h1 : (twos v).length = ∑ a : Fin v, ∑ b : Fin v, if a < b then 1 else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.card_filter, twos, ← List.toFinset_card_of_nodup]
    · congr 1; ext ⟨a, b⟩; simp
    · exact ((List.nodup_finRange v).product (List.nodup_finRange v)).filter _
  have h2 : (twos v).length = ∑ a : Fin v, ∑ b : Fin v, if b < a then 1 else 0 := by
    rw [h1, Finset.sum_comm]
  have h3 : ∑ a : Fin v, ∑ b : Fin v, ((if a < b then 1 else 0) + (if b < a then 1 else 0) +
      if a = b then 1 else 0) = v * v := by
    have : ∀ a b : Fin v, ((if a < b then 1 else 0) + (if b < a then 1 else 0) +
        if a = b then 1 else 0) = 1 := fun a b => by
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, h.ne, h.not_gt]
      · simp
      · simp [h, h.ne', h.not_gt]
    simp [this]
  simp only [Finset.sum_add_distrib, ← h1, ← h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h3
  omega

theorem length_pairs {v : ℕ} (g : Group v) : 2 * (pairsOf g).length ≤ v * v := by
  have h1 := length_twos v
  have h2 := List.length_filter_le (fun p : Fin v × Fin v => decide (g p.1 p.2 = 0)) (twos v)
  rw [pairsOf, List.length_map]; omega

/-- The program's bound for `v` people and `m` pairs of friends. -/
theorem bound (v m : ℕ) (hm : 2 * m ≤ v * v) : v * perPerson v m + v.log2 + 8 ≤
    v * (57 + 9 * v.log2) * m + (v * v + v * (36 + 6 * v.log2) + v.log2 + 8) := by
  have hl : m.log2 ≤ 2 * v.log2 := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact Nat.zero_le _
    · refine Nat.le_of_lt_succ ((Nat.log2_lt h.ne').mpr ?_)
      have h1 := Nat.lt_log2_self (n := v)
      have h2 := Nat.mul_le_mul h1.le h1.le
      rw [← pow_add, show v.log2 + 1 + (v.log2 + 1) = 2 * v.log2 + 1 + 1 by ring, pow_succ] at h2
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · omega
      · have := Nat.mul_lt_mul'' h1 h1
        rw [← pow_add, show v.log2 + 1 + (v.log2 + 1) = 2 * v.log2 + 1 + 1 by ring, pow_succ] at this
        rw [Nat.succ_eq_add_one]; omega
  calc _ ≤ v * (m * ((28 + 2 * (2 * v.log2) + v.log2) + (29 + 2 * (2 * v.log2))) + v + 36 +
        2 * v.log2 + 2 * (2 * v.log2)) + v.log2 + 8 := by
        simp only [perPerson, perMark, perLook]; gcongr
    _ = _ := by ring

/-- 16 times the average over all groups of v people. -/
theorem mean (v : ℕ) : 16 * ∑ g : Group v, (v * perPerson v (pairsOf g).length + v.log2 + 8) ≤
    Fintype.card (Group v) *
      (Lists.polyAt [128, 576, 0, 57] v + Lists.polyAt [16, 96, 0, 9] v * v.log2) := by
  have h1 := sum_friends (twos v)
  have h2 := length_twos v
  have h3 : ∀ g : Group v, ((twos v).filter fun p => g p.1 p.2 = 0).length = (pairsOf g).length :=
    fun g => by rw [pairsOf, List.length_map]
  simp only [h3] at h1
  refine le_trans (Nat.mul_le_mul_left 16 (Finset.sum_le_sum fun g _ => bound v _ (length_pairs g))) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  generalize ∑ g : Group v, (pairsOf g).length = s at h1 ⊢
  generalize Fintype.card (Group v) = c at h1 ⊢
  generalize (twos v).length = l at h1 h2
  generalize v.log2 = b
  calc 16 * (v * (57 + 9 * b) * s + c * (v * v + v * (36 + 6 * b) + b + 8))
      = 2 * (v * (57 + 9 * b)) * (8 * s) + 16 * (c * (v * v + v * (36 + 6 * b) + b + 8)) := by ring
    _ = c * ((v * (57 + 9 * b)) * (2 * l) + 16 * (v * v + v * (36 + 6 * b) + b + 8)) := by
        rw [h1]; ring
    _ ≤ c * ((v * (57 + 9 * b)) * (2 * l + v) + 16 * (v * (36 + 6 * b) + b + 8)) := by
        refine Nat.mul_le_mul_left c ?_
        nlinarith [Nat.zero_le (v * v * b), Nat.zero_le (v * v)]
    _ = _ := by rw [h2]; simp only [Lists.polyAt]; ring

/-- The program takes at most 206,659 steps on average. -/
theorem certificate : Certified problem program 206659 1 :=
  Sized.certify (fun x => x.1 * perPerson x.1 (pairsOf x.2).length + x.1.log2 + 8) 16
    [128, 576, 0, 57] [16, 96, 0, 9] 6 (by decide +kernel) (by decide +kernel) trivial
    (fun x => spec x.1 _ (pairs_in x.2)) mean (by decide +kernel)

end Submission
