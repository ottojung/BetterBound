import BetterBound.Problems.Reach
import BetterBound.Certify

/-! # The starting program for `reach`

It marks the first town, then follows every road once for each town, and marks the town at the
end of a road that starts in a marked town.
-/

set_option linter.unusedSimpArgs false
open BetterBound BetterBound.Problems BetterBound.Problems.Reach

namespace Submission

section

def program : Program := scheme_file! "program.scm"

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
    Calls program 0 [.vec id, .vec H.length, .int k] ⟨H ++ [seen.map .bool], t⟩ fun _ s =>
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
        Calls program 0 [.vec id, .vec H.length, .int (k + 1 : Nat)]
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
    Calls program 1 [.vec id, .vec H.length, .int n] ⟨H ++ [seen.map .bool], t⟩ fun _ s =>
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

/-- `program` says whether you can drive from the first town to the last. -/
theorem spec (v : Nat) (roads : Roads) (hv : 0 < v) (hr : ∀ r ∈ roads, r.1 < v ∧ r.2 < v) :
    program.Answers (args v roads) fun d n =>
      Correct v roads d ∧
        n ≤ v * perRound v roads.length + v + v.log2 + 16 := by
  obtain ⟨-, hs⟩ := (roadsData roads).put_spec []
  obtain ⟨id, h1, hH⟩ := holds_of_shows hs
  simp only [Program.Answers, args, putAll, Data.put, h1]
  generalize ((roadsData roads).put []).2 = H at hH
  show Calls program 2 _ _ _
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

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 15 := sizedBy_sized Map 15

theorem roads_in {n : ℕ} (m : Map n) : ∀ r ∈ roadsOf m, r.1 < n + 1 ∧ r.2 < n + 1 := by
  intro r hr
  simp only [roadsOf, List.mem_map] at hr
  obtain ⟨k, -, rfl⟩ := hr
  exact ⟨Nat.div_lt_of_lt_mul k.isLt, Nat.mod_lt _ (by omega)⟩

theorem roads_length {n : ℕ} (m : Map n) : (roadsOf m).length ≤ (n + 1) * (n + 1) := by
  rw [roadsOf, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- The program's bound in the number of towns alone. -/
theorem bound (v m : ℕ) (hm : m ≤ v * v) : v * perRound v m + v + v.log2 + 16 ≤
    Lists.polyAt [16, 20, 0, 29] v + Lists.polyAt [1, 3, 0, 4] v * v.log2 := by
  have hl : m.log2 ≤ 2 * v.log2 + 1 := by
    have := log2_mono hm; have := log2_mul_le v v; omega
  calc _ ≤ v * ((v * v) * (27 + 2 * (2 * v.log2 + 1)) + 18 + (2 * v.log2 + 1) + v.log2) +
        v + v.log2 + 16 := by simp only [perRound, perRoad]; gcongr
    _ = _ := by simp only [Lists.polyAt]; ring

/-- The program takes at most 1,380,064 steps on average. -/
theorem certificate : Certified problem program 1380064 1 :=
  sizedBy.certify (Lists.succP [16, 20, 0, 29]) (Lists.succP [1, 3, 0, 4]) 1 1 6
    (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec _ _ (by omega) (roads_in x.2)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [Lists.polyAt_succP, Lists.polyAt_succP, one_mul]
      exact le_trans h2 (bound _ _ (roads_length x.2))⟩)
    (by decide +kernel)

end Submission
