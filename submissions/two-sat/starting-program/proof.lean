import BetterBound.Problems.TwoSat
import BetterBound.Certify

/-! # The starting program for `two-sat`

If one statement of a condition is false, the other has to be true. So a condition gives two
arrows between statements: from "not a" to b, and from "not b" to a. For each unknown v the
program follows the arrows from "v is false", to see whether they lead to "v is true", and then
the same the other way. If both is so for some v, the conditions cannot all hold, and otherwise
they can.

Statement s is at place n + s, where n is the number of conditions.
-/

set_option linter.unusedSimpArgs false
open BetterBound BetterBound.Problems BetterBound.Problems.TwoSat

namespace Submission

def program : Program := scheme_file! "program.scm"

/-! ## Following arrows -/

/-- `(i, j)` is an arrow from place `i` to place `j`. -/
abbrev Arrows := List (Nat × Nat)

/-- The arrows lead from `i` to `j`. -/
inductive Path (E : Arrows) : Nat → Nat → Prop
  | here (i : Nat) : Path E i i
  | step {i j k : Nat} : (i, j) ∈ E → Path E j k → Path E i k

theorem Path.snoc {E i j k} (h : Path E i j) (hr : (j, k) ∈ E) : Path E i k := by
  induction h with
  | here => exact .step hr (.here _)
  | step h₁ _ ih => exact .step h₁ (ih hr)

theorem Path.trans {E i j k} (h : Path E i j) (h' : Path E j k) : Path E i k := by
  induction h with
  | here => exact h'
  | step h₁ _ ih => exact .step h₁ (ih h')

/-- One look at an arrow. -/
def mark (s : List Bool) (r : Nat × Nat) : List Bool :=
  if s[r.1]? = some true then s.set r.2 true else s

/-- One round over all arrows. -/
def round (E : Arrows) (s : List Bool) : List Bool := E.foldl mark s

def rounds (E : Arrows) : Nat → List Bool → List Bool
  | 0, s => s
  | k + 1, s => rounds E k (round E s)

/-- Every place marked in `a` is marked in `b`, which has as many places. -/
def Grows (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ j : Nat, a[j]? = some true → b[j]? = some true

theorem Grows.trans {a b c} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c :=
  ⟨h₁.1.trans h₂.1, fun j h => h₂.2 j (h₁.2 j h)⟩

theorem grows_mark (s r) : Grows s (mark s r) := by
  unfold mark; split
  · refine ⟨by simp, fun j h => ?_⟩
    have := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.getElem?_set]; split <;> simp_all
  · exact ⟨rfl, fun _ h => h⟩

theorem grows_round (E s) : Grows s (round E s) := by
  induction E generalizing s with
  | nil => exact ⟨rfl, fun _ h => h⟩
  | cons r rs ih => exact (grows_mark s r).trans (ih _)

theorem round_follows {E : Arrows} {s : List Bool} {a b : Nat} (h : (a, b) ∈ E)
    (ha : s[a]? = some true) (hb : b < s.length) : (round E s)[b]? = some true := by
  induction E generalizing s with
  | nil => simp at h
  | cons r rs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · refine (grows_round rs _).2 b ?_
      simp [mark, ha, hb]
    · exact ih h ((grows_mark s r).2 a ha) (by rw [← (grows_mark s r).1]; exact hb)

theorem rounds_length (E k s) : (rounds E k s).length = s.length := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [rounds, ih, ← (grows_round E s).1]

/-- Only places that the arrows lead to are marked. -/
theorem sound_round {E all : Arrows} {f : Nat} (hsub : ∀ r ∈ E, r ∈ all) {s : List Bool}
    (h : ∀ j : Nat, s[j]? = some true → Path all f j) :
    ∀ j : Nat, (round E s)[j]? = some true → Path all f j := by
  induction E generalizing s with
  | nil => exact h
  | cons r rs ih =>
    refine ih (fun r hr => hsub r (by simp [hr])) (fun j hj => ?_)
    unfold mark at hj; split at hj
    · next hr =>
      rw [List.getElem?_set] at hj; split at hj
      · next e => subst e; exact (h _ hr).snoc (hsub r (by simp))
      · exact h j hj
    · exact h j hj

/-- Marking more places raises their number, unless nothing changed. -/
theorem count_lt : ∀ {a b : List Bool}, Grows a b → a ≠ b → a.count true < b.count true
  | [], [], _, h => absurd rfl h
  | [], _ :: _, h, _ => by simp [Grows] at h
  | _ :: _, [], h, _ => by simp [Grows] at h
  | x :: a, y :: b, h, hne => by
    have h0 : x = true → y = true := fun hx => by simpa using h.2 0 (by simp [hx])
    have ht : Grows a b :=
      ⟨by simpa using h.1, fun j hj => by simpa using h.2 (j + 1) (by simpa using hj)⟩
    by_cases hab : a = b
    · subst hab; cases x <;> cases y <;> simp_all
    · have := count_lt ht hab
      cases x <;> cases y <;> simp_all <;> omega

/-- After enough rounds, another round changes nothing. -/
theorem rounds_fixed (E : Arrows) (k : Nat) (s : List Bool) (h : s.length < k + s.count true) :
    round E (rounds E k s) = rounds E k s := by
  induction k generalizing s with
  | zero => exact absurd h (by have := List.count_le_length (a := true) (l := s); omega)
  | succ k ih =>
    by_cases hs : s = round E s
    · have : ∀ k, rounds E k s = s := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [rounds, ← hs, ih]
      rw [this]; exact hs.symm
    · refine ih _ ?_
      have := count_lt (grows_round E s) hs
      have := (grows_round E s).1
      omega

theorem rounds_right {E : Arrows} {v f : Nat} (hf : f < v) (hr : ∀ r ∈ E, r.2 < v) (j : Nat) :
    (rounds E v ((List.replicate v false).set f true))[j]? = some true ↔ Path E f j := by
  generalize hs : (List.replicate v false).set f true = s
  have hl : s.length = v := by simp [← hs]
  have h0 : s[f]? = some true := by simp [← hs, hf]
  have grow : ∀ k s, Grows s (rounds E k s) := fun k => by
    induction k with
    | zero => exact fun s => ⟨rfl, fun _ h => h⟩
    | succ k ih => exact fun s => (grows_round E s).trans (ih _)
  constructor
  · have : ∀ k s, (∀ j : Nat, s[j]? = some true → Path E f j) →
        ∀ j : Nat, (rounds E k s)[j]? = some true → Path E f j := fun k => by
      induction k with
      | zero => exact fun s h => h
      | succ k ih => exact fun s h => ih _ (sound_round (fun _ h => h) h)
    refine this v s (fun j hj => ?_) j
    rw [← hs, List.getElem?_set] at hj; split at hj
    · next e => subst e; exact .here _
    · rw [List.getElem?_replicate] at hj; split at hj <;> simp at hj
  · have hf := rounds_fixed E v s (by
      have : 0 < s.count true := List.count_pos_iff.mpr (List.mem_of_getElem? h0)
      omega)
    have : ∀ {a b}, Path E a b → (rounds E v s)[a]? = some true →
        (rounds E v s)[b]? = some true := fun h => by
      induction h with
      | here => exact id
      | step h _ ih =>
        intro ha; refine ih ?_
        rw [← hf]; exact round_follows h ha (by rw [← (grow v s).1, hl]; exact hr _ h)
    exact fun h => this h ((grow v s).2 f h0)

/-! ## What the arrows of the conditions say -/

/-- The two arrows of a condition. -/
def arrows (n : Nat) (cs : List Condition) : Arrows :=
  cs.flatMap fun c => [(((n : Int) - c.1).toNat, ((n : Int) + c.2).toNat),
    (((n : Int) - c.2).toNat, ((n : Int) + c.1).toNat)]

/-- A statement about an unknown from 1 to n. -/
def Valid (n : Nat) (s : Int) : Prop := 1 ≤ s.natAbs ∧ s.natAbs ≤ n

def AllValid (n : Nat) (cs : List Condition) : Prop := ∀ c ∈ cs, Valid n c.1 ∧ Valid n c.2

/-- The arrows from "v is false" lead to "v is true", and the other way round. -/
def Stuck (n : Nat) (cs : List Condition) (v : Nat) : Prop :=
  Path (arrows n cs) (n - v) (n + v) ∧ Path (arrows n cs) (n + v) (n - v)

section
variable {n : Nat} {cs : List Condition} (hc : AllValid n cs)
include hc

theorem arrows_iff {i j : Nat} : (i, j) ∈ arrows n cs ↔ ∃ c ∈ cs,
    ((i : Int) = n - c.1 ∧ (j : Int) = n + c.2) ∨ ((i : Int) = n - c.2 ∧ (j : Int) = n + c.1) := by
  simp only [arrows, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  refine exists_congr fun c => and_congr_right fun h => ?_
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc c h
  constructor
  · rintro (⟨h5, h6⟩ | ⟨h5, h6⟩)
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
  · rintro (⟨h5, h6⟩ | ⟨h5, h6⟩)
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩

theorem arrow_le {i j : Nat} (h : (i, j) ∈ arrows n cs) : i ≤ 2 * n ∧ j ≤ 2 * n := by
  obtain ⟨c, h1, h2⟩ := (arrows_iff hc).mp h
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hc c h1
  omega

/-- Every arrow has one back between the opposite statements. -/
theorem arrow_back {i j : Nat} (h : (i, j) ∈ arrows n cs) :
    (2 * n - j, 2 * n - i) ∈ arrows n cs := by
  have hl := arrow_le hc h
  obtain ⟨c, h1, h2⟩ := (arrows_iff hc).mp h
  refine (arrows_iff hc).mpr ⟨c, h1, ?_⟩
  rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact .inr ⟨by omega, by omega⟩
  · exact .inl ⟨by omega, by omega⟩

theorem path_le {i j : Nat} (h : Path (arrows n cs) i j) : i ≤ 2 * n → j ≤ 2 * n := by
  induction h with
  | here => exact id
  | step h _ ih => exact fun _ => ih (arrow_le hc h).2

theorem path_back {i j : Nat} (h : Path (arrows n cs) i j) :
    Path (arrows n cs) (2 * n - j) (2 * n - i) := by
  induction h with
  | here => exact .here _
  | step h _ ih => exact ih.snoc (arrow_back hc h)

/-- If all conditions hold, what is true leads only to what is true. -/
theorem path_holds {a : Nat → Bool} (ha : ∀ c ∈ cs, Met a c) {i j : Nat}
    (h : Path (arrows n cs) i j) : Holds a ((i : Int) - n) → Holds a ((j : Int) - n) := by
  have no {s : Int} (hs : s ≠ 0) (h1 : Holds a (-s)) (h2 : Holds a s) : False := by
    unfold Holds at h1 h2
    rw [Int.natAbs_neg, h2] at h1
    have : (0 < s) ↔ (0 < -s) := by simpa using h1
    omega
  induction h with
  | here => exact id
  | step h _ ih =>
    intro hi; refine ih ?_
    obtain ⟨c, h1, h2⟩ := (arrows_iff hc).mp h
    obtain ⟨⟨h3, -⟩, h4, -⟩ := hc c h1
    rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [h5, show (n : Int) - c.1 - n = -c.1 by omega] at hi
      rw [h6, show (n : Int) + c.2 - n = c.2 by omega]
      exact (ha c h1).resolve_left fun h => no (by omega) hi h
    · rw [h5, show (n : Int) - c.2 - n = -c.2 by omega] at hi
      rw [h6, show (n : Int) + c.1 - n = c.1 by omega]
      exact (ha c h1).resolve_right fun h => no (by omega) hi h

/-- If no unknown is stuck, the first k of them can be settled, with all that follows. -/
theorem settle (h : ∀ v, 1 ≤ v → v ≤ n → ¬ Stuck n cs v) (k : Nat) (hk : k ≤ n) :
    ∃ S : Nat → Prop, (∀ i, S i → i ≤ 2 * n) ∧ (∀ i j, S i → (i, j) ∈ arrows n cs → S j) ∧
      (∀ i, S i → ¬ S (2 * n - i)) ∧ ∀ v, 1 ≤ v → v ≤ k → S (n + v) ∨ S (n - v) := by
  induction k with
  | zero => exact ⟨fun _ => False, by simp, by simp, by simp, by omega⟩
  | succ k ih =>
    obtain ⟨S, h1, h2, h3, h4⟩ := ih (by omega)
    by_cases h5 : S (n + (k + 1)) ∨ S (n - (k + 1))
    · refine ⟨S, h1, h2, h3, fun v hv hv' => ?_⟩
      rcases Nat.lt_or_ge v (k + 1) with h | h
      · exact h4 v hv (by omega)
      · rw [show v = k + 1 by omega]; exact h5
    · obtain ⟨x, hx, h6, h7, h8⟩ : ∃ x, x ≤ 2 * n ∧ ¬ S (2 * n - x) ∧
          ¬ Path (arrows n cs) x (2 * n - x) ∧ (x = n + (k + 1) ∨ x = n - (k + 1)) := by
        have h9 := h (k + 1) (by omega) hk
        have e1 : 2 * n - (n + (k + 1)) = n - (k + 1) := by omega
        have e2 : 2 * n - (n - (k + 1)) = n + (k + 1) := by omega
        by_cases h10 : Path (arrows n cs) (n + (k + 1)) (n - (k + 1))
        · exact ⟨n - (k + 1), by omega, by rw [e2]; exact fun h => h5 (.inl h),
            by rw [e2]; exact fun h => h9 ⟨h, h10⟩, .inr rfl⟩
        · exact ⟨n + (k + 1), by omega, by rw [e1]; exact fun h => h5 (.inr h),
            by rw [e1]; exact h10, .inl rfl⟩
      have closed : ∀ {i j}, Path (arrows n cs) i j → S i → S j := fun h => by
        induction h with
        | here => exact id
        | step h _ ih => exact fun hi => ih (h2 _ _ hi h)
      refine ⟨fun i => S i ∨ Path (arrows n cs) x i, ?_, ?_, ?_, ?_⟩
      · rintro i (h | h)
        · exact h1 i h
        · exact path_le hc h hx
      · rintro i j (h | h) hij
        · exact .inl (h2 i j h hij)
        · exact .inr (h.snoc hij)
      · rintro i (hi | hi) (hj | hj)
        · exact h3 i hi hj
        · have := path_back hc hj
          rw [show 2 * n - (2 * n - i) = i by have := h1 i hi; omega] at this
          exact h6 (closed this hi)
        · have := path_back hc hi
          exact h6 (closed this hj)
        · have := path_back hc hj
          rw [show 2 * n - (2 * n - i) = i by have := path_le hc hi hx; omega] at this
          exact h7 (hi.trans this)
      · intro v hv hv'
        rcases Nat.lt_or_ge v (k + 1) with h | h
        · exact (h4 v hv (by omega)).imp .inl .inl
        · rw [show v = k + 1 by omega]
          rcases h8 with e | e
          · left; right; rw [← e]; exact .here _
          · right; right; rw [← e]; exact .here _

/-- All conditions can hold just if no unknown is stuck. -/
theorem satisfiable_iff : Satisfiable cs ↔ ∀ v, 1 ≤ v → v ≤ n → ¬ Stuck n cs v := by
  constructor
  · rintro ⟨a, ha⟩ v hv hv' ⟨h1, h2⟩
    have h1 := path_holds hc ha h1
    have h2 := path_holds hc ha h2
    rw [show ((n - v : Nat) : Int) - n = -v by omega, show ((n + v : Nat) : Int) - n = v by omega]
      at h1 h2
    simp only [Holds, Int.natAbs_neg, Int.natAbs_natCast, show (0 : Int) < v by omega,
      show ¬ (0 : Int) < -v by omega, decide_true, decide_false] at h1 h2
    cases h : a v <;> simp [h] at h1 h2
  · intro h
    obtain ⟨S, h1, h2, h3, h4⟩ := settle hc h n (Nat.le_refl _)
    classical
    refine ⟨fun v => decide (S (n + v)), fun c hm => ?_⟩
    have holds (s : Int) (hs : Valid n s) (h : S (n + s).toNat) :
        Holds (fun v => decide (S (n + v))) s := by
      obtain ⟨h5, h6⟩ := hs
      unfold Holds
      simp only [decide_eq_decide]
      constructor
      · intro h7; refine Decidable.byContradiction fun h8 => h3 _ h ?_
        rwa [show 2 * n - (n + s).toNat = n + s.natAbs by omega]
      · intro h7; rwa [show n + s.natAbs = (n + s).toNat by omega]
    obtain ⟨v1, v2⟩ := hc c hm
    have h5 : S (n + c.1).toNat ∨ S (n - c.1).toNat := by
      have := h4 c.1.natAbs v1.1 v1.2
      rcases Int.natAbs_eq c.1 with e | e
      · rwa [show (n + c.1).toNat = n + c.1.natAbs by omega,
          show (n - c.1).toNat = n - c.1.natAbs by omega]
      · rwa [show (n + c.1).toNat = n - c.1.natAbs by have := v1.2; omega,
          show (n - c.1).toNat = n + c.1.natAbs by omega, or_comm]
    rcases h5 with h5 | h5
    · exact .inl (holds _ v1 h5)
    · refine .inr (holds _ v2 (h2 _ _ h5 ((arrows_iff hc).mpr ⟨c, hm, .inl ⟨?_, ?_⟩⟩)))
      · have := v1.2; omega
      · have := v2.2; omega

end

/-! ## The program does that -/

/-- In the heap `H`, vector `id` holds the conditions. -/
def Has (H : Heap) (id : Nat) (cs : List Condition) : Prop :=
  ∃ cells, H[id]? = some cells ∧ cells.length = cs.length ∧
    ∀ (k : Nat) (h : k < cs.length), ∃ i, cells[k]? = some (.vec i) ∧
      H[i]? = some [.int cs[k].1, .int cs[k].2]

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
  obtain ⟨v, h4, h5⟩ := h3.get (i := k) (d := .vec [.int cs[k].1, .int cs[k].2]) (by simp [hk])
  simp only [Shows, ShowsAll] at h5
  obtain ⟨i, c, rfl, h6, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := h5
  exact ⟨i, h4, h6⟩

theorem follow_spec (H : Heap) (seen : List Bool) (i j : Int) (t : Nat)
    (hi : 0 ≤ i ∧ i.toNat < seen.length) (hj : 0 ≤ j ∧ j.toNat < seen.length) :
    Calls program 0 [.vec H.length, .int i, .int j] ⟨H ++ [seen.map .bool], t⟩ fun _ u =>
      u.heap = H ++ [(mark seen (i.toNat, j.toNat)).map .bool] ∧ u.steps ≤ t + 8 := by
  have h1 : (seen.map Val.bool)[i.toNat]? = some (.bool seen[i.toNat]) := by simp [hi.2]
  enter [h1, hi.1, hj.1, hj.2]
  split
  · next h => exact ⟨by simp [mark, hi.2, h], by omega⟩
  · next h => exact ⟨by simp [mark, hi.2, h, List.map_set], by omega⟩

/-- What a condition costs in a round. All numbers are at most N = 2n + 1. -/
def perCondition (N : Nat) : Nat := 52 + 6 * N.log2

/-- What a round costs. -/
def perRound (n N : Nat) : Nat := n * perCondition N + 19 + 2 * N.log2

section
variable {H : Heap} {id n : Nat} {cs : List Condition} (hH : Has H id cs) (hn : cs.length = n)
  (hc : AllValid n cs)
include hH hn hc

theorem look_spec (m k t : Nat) (hk : k + m = n) (seen : List Bool)
    (hs : seen.length = 2 * n + 1) :
    Calls program 1 [.vec id, .vec H.length, .int n, .int k] ⟨H ++ [seen.map .bool], t⟩
      fun _ u => u.heap = H ++ [(round (arrows n (cs.drop k)) seen).map .bool] ∧
        u.steps ≤ t + m * perCondition (2 * n + 1) + (2 * n + 1).log2 + 6 := by
  obtain ⟨cells, h1, h2, h3⟩ := hH
  have he : shorter k n ≤ (2 * n + 1).log2 := shorter_log (by omega)
  induction m generalizing k t seen with
  | zero =>
    enter
    simp [show ¬ k < n by omega, round, arrows, List.drop_of_length_le (show cs.length ≤ k by omega)]
    omega
  | succ m ih =>
    have hk' : k < cs.length := by omega
    obtain ⟨i, h4, h5⟩ := h3 k hk'
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hc _ (List.getElem_mem hk')
    have e1 : longest k 1 (k + 1 : Nat) ≤ (2 * n + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have e2 : longest n cs[k].1 (n - cs[k].1) ≤ (2 * n + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have e3 : longest n cs[k].2 (n + cs[k].2) ≤ (2 * n + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have e4 : longest n cs[k].2 (n - cs[k].2) ≤ (2 * n + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have e5 : longest n cs[k].1 (n + cs[k].1) ≤ (2 * n + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have hm : (m + 1) * perCondition (2 * n + 1) =
        m * perCondition (2 * n + 1) + (52 + 6 * (2 * n + 1).log2) := Nat.succ_mul ..
    enter [keep h1, h4, keep h5]
    rw [ite_eq_left (by omega)]
    refine (follow_spec H seen _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, s1⟩
    step
    have hs1 := (grows_mark seen ((n - cs[k].1).toNat, (n + cs[k].2).toNat)).1
    refine (follow_spec H _ _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, s2⟩
    step
    have hs2 := (grows_mark (mark seen ((n - cs[k].1).toNat, (n + cs[k].2).toNat))
      ((n - cs[k].2).toNat, (n + cs[k].1).toNat)).1
    refine (ih (k + 1) _ (by omega) _ (by omega) (shorter_log (by omega))).mono
      fun v u ⟨h6, h7⟩ => ⟨?_, by simp only at s1 s2; omega⟩
    rw [h6, List.drop_eq_getElem_cons hk']
    simp only [arrows, round, List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rounds_spec (m t : Nat) (hm : m ≤ 2 * n + 1) (seen : List Bool)
    (hs : seen.length = 2 * n + 1) :
    Calls program 2 [.vec id, .vec H.length, .int n, .int m] ⟨H ++ [seen.map .bool], t⟩
      fun _ u => u.heap = H ++ [(rounds (arrows n cs) m seen).map .bool] ∧
        u.steps ≤ t + m * perRound n (2 * n + 1) + 4 := by
  induction m generalizing t seen with
  | zero => enter; simp [rounds]
  | succ m ih =>
    have h2 : longest (m + 1 : Nat) 1 m ≤ (2 * n + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h3 : (m + 1) * perRound n (2 * n + 1) = m * perRound n (2 * n + 1) +
      (n * perCondition (2 * n + 1) + 19 + 2 * (2 * n + 1).log2) := Nat.succ_mul ..
    enter
    rw [ite_eq_left (by omega)]
    refine (look_spec hH hn hc n 0 _ (by omega) seen hs).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, h⟩
    step
    refine (ih _ (by omega) _ (by rw [← (grows_round _ _).1, hs])).mono
      fun _ u ⟨h1, h2⟩ => ⟨h1, ?_⟩
    simp only at h; omega

/-- What following the arrows from one place costs. -/
def perPlace (n N : Nat) : Nat := N * perRound n N + 2 * n + 4 * N.log2 + 25

theorem forces_spec (f g : Int) (t : Nat) (hf : 0 ≤ f ∧ f ≤ 2 * n) (hg : 0 ≤ g ∧ g ≤ 2 * n) :
    Calls program 3 [.vec id, .int n, .int f, .int g] ⟨H, t⟩ fun v u =>
      (∃ b, v = .bool b ∧ (b = true ↔ Path (arrows n cs) f.toNat g.toNat)) ∧
        (∃ x, u.heap = H ++ [x]) ∧ u.steps ≤ t + perPlace n (2 * n + 1) := by
  have e1 : longest n n (n + n : Nat) ≤ (2 * n + 1).log2 :=
    longest_log (by omega) (by omega) (by omega)
  have e2 : longest (n + n : Nat) 1 (n + (n + 1) : Nat) ≤ (2 * n + 1).log2 :=
    longest_log (by omega) (by omega) (by omega)
  have hN : n + (n + 1) = 2 * n + 1 := by omega
  have hm : (List.replicate (2 * n + 1) (Val.bool false)).set f.toNat (.bool true) =
      ((List.replicate (2 * n + 1) false).set f.toNat true).map .bool := by simp [List.map_set]
  have hr := rounds_right (E := arrows n cs) (v := 2 * n + 1) (f := f.toNat) (by omega)
    (fun r h => by have := (arrow_le hc (i := r.1) (j := r.2) h).2; omega) g.toNat
  have hl := rounds_length (arrows n cs) (2 * n + 1) ((List.replicate (2 * n + 1) false).set f.toNat true)
  have hi : g.toNat < (rounds (arrows n cs) (2 * n + 1)
      ((List.replicate (2 * n + 1) false).set f.toNat true)).length := by
    rw [hl]; simp; omega
  simp only [List.getElem?_eq_getElem hi, Option.some.injEq] at hr
  rw [hN] at e2
  enter [hN, List.length_replicate, hf.1]
  refine ⟨by omega, ?_⟩
  rw [hm]
  refine (rounds_spec hH hn hc (2 * n + 1) _ (Nat.le_refl _) _ (by simp)).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, h⟩
  have hv : ((rounds (arrows n cs) (2 * n + 1)
      ((List.replicate (2 * n + 1) false).set f.toNat true)).map Val.bool)[g.toNat]? =
      some (.bool (rounds (arrows n cs) (2 * n + 1)
        ((List.replicate (2 * n + 1) false).set f.toNat true))[g.toNat]) := by simp [hi]
  step [hv, hg.1]
  exact ⟨hr, ⟨_, rfl⟩, by simp only [perPlace] at h ⊢; omega⟩

/-- What an unknown costs. -/
def perUnknown (n N : Nat) : Nat := 2 * perPlace n N + 40 + 5 * N.log2

omit hH in
theorem try_spec (v : Nat) : ∀ (H : Heap) (t : Nat), Has H id cs → v ≤ n →
    Calls program 4 [.vec id, .int n, .int v] ⟨H, t⟩ fun r u =>
      (∃ b, r = .bool b ∧ (b = true ↔ ∀ w, 1 ≤ w → w ≤ v → ¬ Stuck n cs w)) ∧
        u.steps ≤ t + v * perUnknown n (2 * n + 1) + 4 := by
  induction v with
  | zero =>
    intro H t hH hv
    enter
    exact ⟨⟨true, rfl, by simp; omega⟩, by omega⟩
  | succ v ih =>
    intro H t hH hv
    have e1 : longest n (v + 1 : Nat) (n - (v + 1 : Nat)) ≤ (2 * n + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have e2 : longest n (v + 1 : Nat) (n + (v + 1) : Nat) ≤ (2 * n + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have e3 : longest (v + 1 : Nat) 1 v ≤ (2 * n + 1).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h3 : (v + 1) * perUnknown n (2 * n + 1) = v * perUnknown n (2 * n + 1) +
      (2 * perPlace n (2 * n + 1) + 40 + 5 * (2 * n + 1).log2) := Nat.succ_mul ..
    have p1 : ((n : Int) - (v + 1 : Nat)).toNat = n - (v + 1) := by omega
    have all (h : ¬ Stuck n cs (v + 1)) : (∀ w, 1 ≤ w → w ≤ v + 1 → ¬ Stuck n cs w) ↔
        ∀ w, 1 ≤ w → w ≤ v → ¬ Stuck n cs w :=
      ⟨fun h' w hw hw' => h' w hw (by omega), fun h' w hw hw' => by
        rcases Nat.lt_or_ge w (v + 1) with h1 | h1
        · exact h' w hw (by omega)
        · rwa [show w = v + 1 by omega]⟩
    enter
    rw [ite_eq_right (by omega)]
    refine (forces_spec hH hn hc _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mono ?_
    rintro _ ⟨_, _⟩ ⟨⟨b, rfl, h4⟩, ⟨x, rfl⟩, h5⟩
    rw [p1, Int.toNat_natCast] at h4
    simp only at h5
    step
    split
    · next hb =>
      subst hb
      refine (ih _ _ (hH.keep _) (by omega)).mono fun r u ⟨⟨b, h6, h7⟩, h8⟩ =>
        ⟨⟨b, h6, h7.trans (all fun h => by simpa using h4.mpr h.1).symm⟩, by omega⟩
    · next hb =>
      have hb : b = true := by simpa using hb
      refine (forces_spec (hH.keep [x]) hn hc _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mono ?_
      rintro _ ⟨_, _⟩ ⟨⟨c, rfl, h6⟩, ⟨y, rfl⟩, h7⟩
      rw [p1, Int.toNat_natCast] at h6
      simp only at h7
      step
      split
      · next hc' =>
        subst hc'
        refine (ih _ _ ((hH.keep _).keep _) (by omega)).mono fun r u ⟨⟨b, h8, h9⟩, h10⟩ =>
          ⟨⟨b, h8, h9.trans (all fun h => by simpa using h6.mpr h.2).symm⟩, by omega⟩
      · next hc' =>
        have hc' : c = true := by simpa using hc'
        exact ⟨⟨false, rfl, by
          simp only [Bool.false_eq_true, false_iff]
          exact fun h => h (v + 1) (by omega) (Nat.le_refl _) ⟨h4.mp hb, h6.mp hc'⟩⟩, by omega⟩

end

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) (cs : List Condition) (hn : cs.length = n) (hc : AllValid n cs) :
    program.Answers (args cs) fun d k =>
      Correct cs d ∧ k ≤ n * perUnknown n (2 * n + 1) + 12 := by
  obtain ⟨-, hs⟩ := (conditionsData cs).put_spec []
  obtain ⟨id, h1, hH⟩ := has_of_shows hs
  simp only [Program.Answers, args, putAll, h1]
  generalize ((conditionsData cs).put []).2 = H at hH
  show Calls program 5 _ _ _
  have ⟨cells, h2, h3, _⟩ := hH
  enter [h2, h3, hn]
  exact (try_spec hn hc n H _ hH (Nat.le_refl _)).mono fun v u ⟨⟨b, h4, h5⟩, h6⟩ =>
    ⟨.bool b, h4, Data.says_bool (h5.trans (satisfiable_iff hc).symm), by omega⟩

/-! ## The average -/

/-- The size of an input, which decides how likely it is: the number of conditions. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 100 := sizedBy_sized Conditions 100

theorem valid_number {m : ℕ} (s : Statement m) : Valid m (number s) := by
  have h1 := s.1.isLt
  have h2 : unknowns m ≤ m := by unfold unknowns; omega
  unfold Valid number; split <;> omega

theorem allValid {m : ℕ} (x : Conditions m) : AllValid m (conditions x) := by
  intro c hc
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
  exact ⟨valid_number _, valid_number _⟩

theorem bound (n : ℕ) : n * perUnknown n (2 * n + 1) + 12 =
    Lists.polyAt [12, 120, 154, 180] n + Lists.polyAt [0, 17, 20, 24] n * (2 * n + 1).log2 := by
  simp only [Lists.polyAt, perUnknown, perPlace, perRound, perCondition]; ring

#eval ([7, 8, 9, 10, 11] : List Nat).map fun k =>
  (Lists.polyMean 100 (Lists.logP [12, 120, 154, 180] [0, 17, 20, 24] 2 1 k) : Rat) / 2 ^ k

theorem certificate : Certified problem program 10000000000 1 :=
  sizedBy.certify [12, 120, 154, 180] [0, 17, 20, 24] 2 1 9
    (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x.1 (conditions x.2) (by simp [conditions]) (allValid x.2)).mono
      fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound _).le⟩)
    (by decide +kernel)

end Submission
