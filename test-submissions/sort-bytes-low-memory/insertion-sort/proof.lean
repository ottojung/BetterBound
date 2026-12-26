import BetterBound.Problems.SortBytesLowMemory

/-!
# Insertion sort, in the input vector

Inserting `x` moves the larger numbers before it one place on, so the steps depend on how
many pairs of numbers stand in the wrong order (`wrong`). A list and its reverse are equally
likely, and each pair stands in the wrong order in at most one of the two (`wrong_reverse`).
So on average it is at most half of the pairs.
-/

open scoped ENNReal
open BetterBound BetterBound.Problems BetterBound.Problems.SortBytes

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- The cells of a vector that holds the numbers `l`. -/
def nums (l : List Nat) : List Val := l.map fun n : Nat => .int n

@[simp, wp] theorem length_nums (l) : (nums l).length = l.length := List.length_map _

theorem get_nums (D : List Nat) (x : Nat) (R : List Nat) :
    (nums (D ++ x :: R))[D.length]? = some (.int x) := by simp [nums]

theorem set_nums (D : List Nat) (w x : Nat) (R : List Nat) :
    (nums (D ++ w :: R)).set D.length (.int x) = nums (D ++ x :: R) := by simp [nums]

/-- Numbers from 0 to 255. -/
def Small (l : List Nat) : Prop := ∀ a ∈ l, a < 256

/-- How many numbers of `l` are larger than `x`. -/
def larger (x : Nat) (l : List Nat) : Nat := l.countP (x < ·)

/-- How many pairs of numbers of `l` stand in the wrong order. -/
def wrong : List Nat → Nat
  | [] => 0
  | x :: l => l.countP (· < x) + wrong l

theorem wrong_concat (l : List Nat) (x : Nat) : wrong (l ++ [x]) = wrong l + larger x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.cons_append, wrong, larger, List.countP_append, List.countP_cons,
      List.countP_nil, ih, decide_eq_true_eq]
    omega

/-- A list and its reverse together have each pair in the wrong order at most once. -/
theorem wrong_reverse (l : List Nat) :
    2 * (wrong l + wrong l.reverse) + l.length ≤ l.length * l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have h : l.countP (· < x) + larger x l ≤ l.length := by
      clear ih
      induction l with
      | nil => exact Nat.le_refl _
      | cons y l ih =>
        simp only [larger, List.countP_cons, List.length_cons, decide_eq_true_eq] at ih ⊢
        split <;> split <;> omega
    rw [List.reverse_cons, wrong_concat, wrong, show larger x l.reverse = larger x l from
      (List.reverse_perm l).countP_eq _]
    simp only [List.length_cons, Nat.succ_mul, Nat.mul_succ]
    omega

/-! ## The program -/

/-- What it costs to pass a larger number, in a list of `m` numbers. -/
def onePass (m : Nat) : Nat := 24 + m.log2

/-- `D` is in order and holds a number that is at most `x`. The place behind it is free. -/
theorem insert_spec (m x : Nat) (hx : x < 256) (n : Nat) : ∀ (D : List Nat) (w : Nat)
    (R : List Nat) (t : Nat), D.length = n → D.length ≤ m → Small D → D.Pairwise (· ≤ ·) →
    (∃ a ∈ D, a ≤ x) →
    Calls program 0 [.vec 0, .int D.length, .int x] ⟨[nums (D ++ w :: R)], t⟩ fun _ s =>
      ∃ D', s.heap = [nums (D' ++ R)] ∧ D'.Perm (x :: D) ∧ D'.Pairwise (· ≤ ·) ∧
        s.steps ≤ t + larger x D * onePass m + 21 + m.log2 := by
  induction n with
  | zero => intro D _ _ _ h _ _ _ ⟨a, ha, _⟩; rw [List.eq_nil_of_length_eq_zero h] at ha; simp at ha
  | succ n ih =>
    intro D w R t hD hm hs ho ⟨a, ha, hax⟩
    obtain ⟨E, y, rfl⟩ : ∃ E y, D = E ++ [y] := by
      rcases List.eq_nil_or_concat D with h | ⟨E, y, h⟩
      · simp [h] at hD
      · exact ⟨E, y, by simpa using h⟩
    have hE : E.length = n := by simpa using hD
    have hy : y < 256 := hs y (by simp)
    obtain ⟨hoE, -, hEy⟩ := List.pairwise_append.mp ho
    have hEy : ∀ b ∈ E, b ≤ y := fun b hb => hEy b hb y (by simp)
    have h0 : (nums (E ++ y :: w :: R))[E.length]? = some (.int y) := get_nums ..
    have h1 : (nums (E ++ y :: w :: R)).set (E.length + 1) (.int y) = nums (E ++ y :: y :: R) := by
      simp [nums]
    have h2 : (nums (E ++ y :: w :: R)).set (E.length + 1) (.int x) = nums (E ++ y :: x :: R) := by
      simp [nums]
    have hc : shorter x y ≤ 7 := shorter_le (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil] at hm
    have hl : longest (E.length + 1 : Nat) 1 E.length ≤ m.log2 := longest_log (by omega) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    enter [h0]
    split
    · next hxy =>
      rw [h1]
      have hr : larger x (E ++ [y]) * onePass m = larger x E * onePass m + (24 + m.log2) := by
        rw [larger, List.countP_append]
        simp only [List.countP_cons, List.countP_nil, hxy, decide_true, ite_true]
        exact Nat.succ_mul ..
      refine ⟨by simp, (ih E y (y :: R) _ hE (by omega) (fun b hb => hs b (by simp [hb])) hoE
        ⟨a, ?_, hax⟩).mono ?_⟩
      · simp at ha; rcases ha with ha | rfl
        · exact ha
        · omega
      · rintro v s ⟨D', h3, h4, h5, h6⟩
        refine ⟨D' ++ [y], by simp [h3], h4.append_right [y], ?_, by omega⟩
        refine List.pairwise_append.mpr ⟨h5, by simp, ?_⟩
        intro b hb c hc; simp at hc; subst hc
        rcases List.mem_cons.mp (h4.mem_iff.mp hb) with rfl | hb
        · omega
        · exact hEy b hb
    · next hxy =>
      rw [h2]
      refine ⟨by simp, E ++ [y] ++ [x], by simp, List.perm_append_singleton .., ?_, by omega⟩
      refine List.pairwise_append.mpr ⟨ho, by simp, ?_⟩
      intro b hb c hc; simp at hb hc; subst hc
      rcases hb with hb | rfl
      · have := hEy b hb; omega
      · omega

/-- What it costs to insert a number, besides passing larger ones. -/
def oneInsert (m : Nat) : Nat := 55 + 3 * m.log2

/-- The numbers of `P` are in order, as `D`, and those of `T` are to be inserted. -/
theorem insert_all_spec (m : Nat) : ∀ (T P D : List Nat) (t : Nat), (P ++ T).length = m →
    Small (P ++ T) → D.Perm P → D.Pairwise (· ≤ ·) → D ≠ [] →
    Calls program 1 [.vec 0, .int D.length] ⟨[nums (D ++ T)], t⟩ fun v s => v = .vec 0 ∧
      ∃ l, s.heap = [nums l] ∧ l.Perm (P ++ T) ∧ l.Pairwise (· ≤ ·) ∧
        s.steps + wrong P * onePass m ≤
          t + wrong (P ++ T) * onePass m + T.length * oneInsert m + 8 + m.log2 := by
  intro T
  induction T with
  | nil =>
    intro P D t hm _ hp ho _
    simp only [List.append_nil] at hm ⊢
    have hl : shorter D.length D.length ≤ m.log2 := shorter_log (by have := hp.length_eq; omega)
    enter
    simp only [Nat.lt_irrefl, ite_false]
    exact ⟨D, rfl, hp, ho, by simp; omega⟩
  | cons x T ih =>
    intro P D t hm hs hp ho hne
    obtain ⟨a, D, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hx : x < 256 := hs x (by simp)
    have ha : a < 256 := hs a (by simp [← hp.mem_iff])
    have hD : Small (a :: D) := fun b hb => hs b (by simp [← hp.mem_iff, List.mem_cons.mp hb])
    have hlen := hp.length_eq
    simp only [List.length_append, List.length_cons] at hm hlen
    have h0 : (nums (a :: (D ++ x :: T)))[D.length + 1]? = some (.int x) := get_nums (a :: D) x T
    have h1 : (nums (a :: (D ++ x :: T)))[0]? = some (.int a) := rfl
    have hc : shorter x a ≤ 7 := shorter_le (by omega)
    have hl : shorter (D.length + 1 : Nat) ((D ++ x :: T).length + 1 : Nat) ≤ m.log2 :=
      shorter_log (by simp; omega)
    have hl' : longest (D.length + 1 : Nat) 1 (D.length + 2 : Nat) ≤ m.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have hw : wrong (P ++ [x]) * onePass m = wrong P * onePass m + larger x (a :: D) * onePass m := by
      rw [wrong_concat, Nat.add_mul, larger, larger, hp.countP_eq]
    have hr : (T.length + 1) * oneInsert m = T.length * oneInsert m + (55 + 3 * m.log2) :=
      Nat.succ_mul ..
    -- the other numbers, once `x` is in its place
    have rest (D' : List Nat) (u : Nat) (hp' : D'.Perm (x :: a :: D)) (ho' : D'.Pairwise (· ≤ ·))
        (hu : u ≤ t + larger x (a :: D) * onePass m + oneInsert m) :
        Calls program 1 [.vec 0, .int (D.length + 2 : Nat)] ⟨[nums (D' ++ T)], u⟩ fun v s =>
          v = .vec 0 ∧ ∃ l, s.heap = [nums l] ∧ l.Perm (P ++ x :: T) ∧ l.Pairwise (· ≤ ·) ∧
            s.steps + wrong P * onePass m ≤ t + (wrong (P ++ x :: T) * onePass m +
              ((T.length + 1) * oneInsert m + (8 + m.log2))) := by
      have hl2 : D'.length = D.length + 2 := hp'.length_eq
      have := ih (P ++ [x]) D' u (by simp; omega) (by simpa using hs)
        (hp'.trans ((List.Perm.cons x hp).trans (List.perm_append_singleton x P).symm)) ho'
        (by intro h; simp [h] at hl2)
      rw [hl2, List.append_assoc] at this
      refine this.mono fun v s ⟨h3, l, h4, h5, h6, h7⟩ => ⟨h3, l, h4, h5, h6, ?_⟩
      simp only [oneInsert, List.cons_append, List.nil_append] at *; omega
    have hsorted := List.pairwise_cons.mp ho
    enter [h0, h1]
    rw [ite_eq_left (show D.length + 1 < (D ++ x :: T).length + 1 by simp)]
    by_cases hxa : x < a
    · rw [ite_eq_left hxa]
      have hh : (nums (a :: (D ++ x :: T))).set 0 (.int x) = nums (x :: D ++ x :: T) := rfl
      rw [hh]
      refine ⟨by omega, (insert_spec m a ha _ (x :: D) x T _ rfl (by simp; omega)
        (fun b hb => ?_) (List.pairwise_cons.mpr ⟨fun b hb => ?_, hsorted.2⟩)
        ⟨x, by simp, by omega⟩).mono ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact hx
        · exact hD b (by simp [hb])
      · have := hsorted.1 b hb; omega
      · rintro _ ⟨_, _⟩ ⟨D', rfl, h3, h4, h5⟩
        step
        refine rest D' _ (h3.trans (.swap ..)) h4 ?_
        have h6 : larger a (x :: D) ≤ larger x (a :: D) := by
          simp only [larger, List.countP_cons, show ¬ a < x by omega, hxa, decide_true, decide_false,
            ite_true, Bool.false_eq_true, ite_false]
          exact Nat.le_succ_of_le (List.countP_mono_left fun b _ h => by simp at h ⊢; omega)
        have := Nat.mul_le_mul_right (onePass m) h6
        simp only [oneInsert] at *; omega
    · rw [ite_eq_right hxa]
      refine (insert_spec m x hx _ (a :: D) x T _ rfl (by simp; omega) hD ho
        ⟨a, by simp, by omega⟩).mono ?_
      rintro _ ⟨_, _⟩ ⟨D', rfl, h3, h4, h5⟩
      step
      refine rest D' _ h3 h4 ?_
      simp only [oneInsert] at *; omega

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (l : List Nat) (hl : Small l) : program.Answers (args l) fun d n =>
    Correct l d ∧ n ≤ wrong l * onePass l.length + l.length * oneInsert l.length + 9 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_nats]
  cases l with
  | nil =>
    enter; enter
    exact ⟨.nums [], ⟨_, _, rfl, rfl, rfl⟩, ⟨[], rfl, .refl _, .nil⟩, by simp [show shorter 1 0 = 0 from rfl]⟩
  | cons a l =>
    enter
    refine (insert_all_spec _ l [a] [a] _ rfl hl (.refl _) (by simp) (by simp)).mono ?_
    rintro v s ⟨rfl, l', h1, h2, h3, h4⟩
    refine ⟨.nums l', ?_, ⟨l', rfl, h2, h3⟩, ?_⟩
    · rw [h1]; exact ⟨_, _, rfl, rfl, showsAll_nats _ _⟩
    · have h5 : wrong [a] = 0 := rfl
      have h6 := Nat.succ_mul l.length (oneInsert (l.length + 1))
      simp only [h5, oneInsert, List.cons_append, List.nil_append, List.length_cons, Nat.succ_eq_add_one] at *
      omega

/-! ## The average -/

/-- A list is as likely as its reverse. -/
theorem mean_reverse (f : List (Fin 256) → ℝ≥0∞) :
    ∑' x, problem.dist x * f x.reverse = ∑' x, problem.dist x * f x := by
  rw [← (Equiv.ofBijective _ List.reverse_involutive.bijective).tsum_eq fun x => problem.dist x * f x]
  refine tsum_congr fun x => ?_
  change Lists.geomUniform (Fin 256) 1000 x * _ = Lists.geomUniform (Fin 256) 1000 x.reverse * _
  rw [Lists.geomUniform_apply, Lists.geomUniform_apply, List.length_reverse]; rfl

/-- The bound on the steps for one list. -/
def cost (x : List (Fin 256)) : ℕ :=
  wrong (x.map Fin.val) * onePass x.length + x.length * oneInsert x.length + 9

/-- Four times the mean of a list and its reverse, as polynomials in the length and its logarithm. -/
theorem cost_reverse (x : List (Fin 256)) : 2 * (cost x + cost x.reverse) ≤
    Lists.polyAt [36, 196, 24] x.length +
      Lists.polyAt [0, 11, 1] x.length * (1 * x.length + 0).log2 := by
  have h := wrong_reverse (x.map Fin.val)
  rw [← List.map_reverse, List.length_map] at h
  have h := Nat.mul_le_mul_right (onePass x.length) h
  simp only [cost, List.length_reverse, Lists.polyAt, onePass, oneInsert, one_mul, add_zero] at h ⊢
  nlinarith

/-- `2 ^ 13` times the mean. -/
theorem mean_cost : ∑' x, problem.dist x * (cost x : ℝ≥0∞) ≤ (17822318 : ℕ) / (1 : ℕ) := by
  have h : ∑' x, problem.dist x * (cost x : ℝ≥0∞) * 2 ^ 13 ≤ (17822318 * 2 ^ 13 : ℕ) := by
    calc ∑' x, problem.dist x * (cost x : ℝ≥0∞) * 2 ^ 13
        = ∑' x, problem.dist x * (((2 ^ 11 * (2 * (cost x + cost x.reverse)) : ℕ)) : ℝ≥0∞) := by
          have h2 := mean_reverse fun x => (cost x : ℝ≥0∞)
          have e : ∀ x, problem.dist x * (((2 ^ 11 * (2 * (cost x + cost x.reverse)) : ℕ)) : ℝ≥0∞) =
              (problem.dist x * (cost x : ℝ≥0∞) + problem.dist x * (cost x.reverse : ℝ≥0∞)) *
                2 ^ 12 := fun x => by push_cast; ring
          simp only [e]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_add, h2]
          ring
      _ ≤ ∑' x, problem.dist x *
            (Lists.polyAt (Lists.logP [36, 196, 24] [0, 11, 1] 1 0 11) x.length : ℝ≥0∞) := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          gcongr
          exact le_trans (Nat.mul_le_mul_left _ (cost_reverse x)) (Lists.le_logP _ _ 1 0 11 _)
      _ ≤ (Lists.polyMean 1000 (Lists.logP [36, 196, 24] [0, 11, 1] 1 0 11) : ℕ) := by
          rw [sizedBy fun n => (Lists.polyAt (Lists.logP [36, 196, 24] [0, 11, 1] 1 0 11) n : ℝ≥0∞)]
          exact Lists.expect_polyAt_le 1000 _
      _ ≤ _ := by exact_mod_cast (by decide +kernel : Lists.polyMean 1000
          (Lists.logP [36, 196, 24] [0, 11, 1] 1 0 11) ≤ 17822318 * 2 ^ 13)
  rw [ENNReal.tsum_mul_right] at h
  rw [Nat.cast_one, div_one]
  push_cast at h
  exact (ENNReal.mul_le_mul_iff_left (by norm_num) (by finiteness)).mp h

/-- Insertion sort takes at most 17,822,318 steps on average. -/
theorem certificate : Certified SortBytesLowMemory.problem program 17822318 1 :=
  SortBytesLowMemory.problem.certify program (fun x => cost x) 17822318 1 (by decide +kernel) (by decide +kernel)
    (by change Program.Without makers program; decide +kernel) (fun x => (spec (x.map Fin.val) fun a ha => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha; exact b.isLt).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, by rw [List.length_map] at h2; exact_mod_cast h2⟩) mean_cost

end Submission
