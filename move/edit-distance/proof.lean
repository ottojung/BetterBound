import BetterBound.Problems.EditDistance
import BetterBound.Certify

/-! # The starting program for `edit-distance`

Row i of the table holds, at each place j, the distance from the first i letters of the first
strand to the first j letters of the second. Row 0 is 0, 1, 2, ..., since from nothing each
letter is put in. Each later row is worked out from the one before it, and the last number of
the last row is the answer.
-/

open scoped ENNReal
open BetterBound BetterBound.Problems BetterBound.Problems.EditDistance

namespace Submission

def program : Program := scheme_file! "program.scm"

/-! ## The rule of the table

It looks at the first letters of the strands. The program looks at the last letters, so it
works on the strands from back to front. -/

/-- The fewest changes that turn `s` into `t`. If both have a first letter, then the first
letter of `s` is matched or replaced, or taken out, or the first letter of `t` is put in. -/
def distance : List Nat → List Nat → Nat
  | [], t => t.length
  | a :: s, [] => (a :: s).length
  | a :: s, b :: t => min (distance s t + if a = b then 0 else 1)
      (min (distance s (b :: t) + 1) (distance (a :: s) t + 1))
termination_by s t => s.length + t.length

theorem distance_nil (s : List Nat) : distance s [] = s.length := by
  cases s <;> simp [distance]

theorem distance_le_max (s t : List Nat) : distance s t ≤ max s.length t.length := by
  induction s generalizing t with
  | nil => simp [distance]
  | cons a s ih =>
    cases t with
    | nil => simp [distance]
    | cons b t =>
      have := ih t
      simp only [distance, List.length_cons]
      split <;> omega

theorem changes_cons {n s t} (c : Nat) (h : Changes n s t) : Changes n (c :: s) (c :: t) := by
  induction h with
  | none => exact .none _
  | one h _ ih =>
    refine .one ?_ ih
    cases h with
    | putIn l r a => exact .putIn (c :: l) r a
    | takeOut l r a => exact .takeOut (c :: l) r a
    | replace l r a b => exact .replace (c :: l) r a b

/-- So many changes are enough. -/
theorem changes_distance (s t : List Nat) : Changes (distance s t) s t := by
  induction s, t using distance.induct with
  | case1 t =>
    rw [distance]
    induction t with
    | nil => exact .none _
    | cons b t ih => exact .one (.putIn [] [] b) (changes_cons b ih)
  | case2 a s =>
    rw [distance]
    generalize a :: s = s
    induction s with
    | nil => exact .none _
    | cons a s ih => exact .one (.takeOut [] s a) ih
  | case3 a s b t ih1 ih2 ih3 =>
    rw [distance]
    generalize hn : min (distance s t + _) _ = n
    rcases (by omega : n = distance s t + (if a = b then 0 else 1) ∨
      n = distance s (b :: t) + 1 ∨ n = distance (a :: s) t + 1) with rfl | rfl | rfl
    · split
      · next h => subst h; exact changes_cons a ih1
      · exact .one (.replace [] s a b) (changes_cons b ih1)
    · exact .one (.takeOut [] s a) ih2
    · exact .one (.putIn [] (a :: s) b) (changes_cons b ih3)

theorem distance_cons_right (s : List Nat) (b : Nat) (t : List Nat) :
    distance s (b :: t) ≤ distance s t + 1 := by
  cases s with
  | nil => simp [distance]
  | cons a s => rw [distance]; omega

/-- One change to a strand changes the distance by one at most. -/
theorem distance_change {s t : List Nat} (h : Change s t) (u : List Nat) :
    distance s u ≤ distance t u + 1 := by
  have front {s t : List Nat} (h : ∀ u, distance s u ≤ distance t u + 1) (a : Nat) (u) :
      distance (a :: s) u ≤ distance (a :: t) u + 1 := by
    induction u with
    | nil => have := h []; simp only [distance_nil, List.length_cons] at this ⊢; omega
    | cons b u ih =>
      have := h u; have := h (b :: u)
      simp only [distance]; omega
  have fronts {s t : List Nat} (h : ∀ u, distance s u ≤ distance t u + 1) (l : List Nat) :
      ∀ u, distance (l ++ s) u ≤ distance (l ++ t) u + 1 := by
    induction l with
    | nil => exact h
    | cons a l ih => exact front ih a
  cases h with
  | putIn l r a =>
    refine fronts (fun u => ?_) l u
    induction u with
    | nil => simp only [distance_nil, List.length_cons]; omega
    | cons b u ih => have := distance_cons_right r b u; rw [distance]; omega
  | takeOut l r a =>
    refine fronts (fun u => ?_) l u
    cases u with
    | nil => simp [distance_nil]
    | cons b u => rw [distance]; omega
  | replace l r a b =>
    refine fronts (fun u => ?_) l u
    induction u with
    | nil => simp [distance_nil]
    | cons c u ih => simp only [distance]; split <;> split <;> omega

/-- Fewer changes are not enough. -/
theorem distance_le {n s t} (h : Changes n s t) : distance s t ≤ n := by
  induction h with
  | none s =>
    induction s with
    | nil => simp [distance]
    | cons a s ih => rw [distance]; simp only [ite_true]; omega
  | one h _ ih => have := distance_change h; exact Nat.le_trans (this _) (by omega)

theorem changes_reverse {n s t} (h : Changes n s t) : Changes n s.reverse t.reverse := by
  induction h with
  | none => exact .none _
  | one h _ ih =>
    refine .one ?_ ih
    cases h with
    | putIn l r a => simpa using Change.putIn r.reverse l.reverse a
    | takeOut l r a => simpa using Change.takeOut r.reverse l.reverse a
    | replace l r a b => simpa using Change.replace r.reverse l.reverse a b

/-- Row `i`, place `j` of the table. -/
def table (s t : List Nat) (i j : Nat) : Nat := distance (s.take i).reverse (t.take j).reverse

theorem correct_table (s t : List Nat) : Correct s t (.int (table s t s.length t.length)) := by
  simp only [table, List.take_length]
  exact ⟨_, rfl, by simpa using changes_reverse (changes_distance s.reverse t.reverse),
    fun m h => distance_le (changes_reverse h)⟩

theorem table_top (s t : List Nat) (j : Nat) (h : j ≤ t.length) : table s t 0 j = j := by
  simp [table, distance]; omega

theorem table_left (s t : List Nat) (i : Nat) (h : i ≤ s.length) : table s t i 0 = i := by
  simp [table, distance_nil]; omega

theorem table_le (s t : List Nat) (i j : Nat) : table s t i j ≤ max i j := by
  refine Nat.le_trans (distance_le_max _ _) ?_
  simp only [List.length_reverse, List.length_take]; omega

theorem table_succ (s t : List Nat) (i j : Nat) (hi : i < s.length) (hj : j < t.length) :
    table s t (i + 1) (j + 1) = min (table s t i j + if s[i] = t[j] then 0 else 1)
      (min (table s t i (j + 1) + 1) (table s t (i + 1) j + 1)) := by
  have h (l : List Nat) (k : Nat) (h : k < l.length) :
      (l.take (k + 1)).reverse = l[k] :: (l.take k).reverse := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; simp
  simp only [table, h s i hi, h t j hj, distance]

/-! ## The program does that -/

theorem smaller_spec (a b k : Nat) (s : State) (h : a < 2 ^ (k + 1) ∨ b < 2 ^ (k + 1)) :
    Calls program 0 [.int a, .int b] s fun v s' =>
      v = .int (min a b : Nat) ∧ s'.heap = s.heap ∧ s'.steps ≤ s.steps + 6 + k := by
  have : shorter a b ≤ k := shorter_le (by omega)
  enter
  split
  · rw [Nat.min_eq_left (by omega)]; exact ⟨rfl, by omega⟩
  · rw [Nat.min_eq_right (by omega)]; exact ⟨rfl, by omega⟩

/-- The cells of a vector that holds the numbers `l`. -/
def nums (l : List Nat) : List Val := l.map fun n : Nat => .int n

@[simp, wp] theorem length_nums (l) : (nums l).length = l.length := List.length_map _

theorem get_nums {l : List Nat} {i : Nat} (h : i < l.length) :
    (nums l)[i]? = some (.int l[i]) := by simp [nums, h]

section
variable {s t : List Nat}

/-- The cells hold row `i` of the table. -/
def Row (s t : List Nat) (i : Nat) (cells : List Val) : Prop :=
  cells.length = t.length + 1 ∧ ∀ j ≤ t.length, cells[j]? = some (.int (table s t i j))

/-- The binary digits after the first of the largest numbers that come up. -/
def digits (s t : List Nat) : Nat := (s.length + t.length + 1).log2

theorem countUp_spec (H : Heap) (n : Nat) : ∀ (j k : Nat) (row : List Val), j + n = t.length + 1 →
    row.length = t.length + 1 → (∀ m < j, row[m]? = some (.int m)) →
    Calls program 1 [.vec H.length, .int j] ⟨H ++ [row], k⟩ fun _ u =>
      ∃ row, u.heap = H ++ [row] ∧ Row s t 0 row ∧
        u.steps ≤ k + n * (15 + 2 * digits s t) + digits s t + 7 := by
  induction n with
  | zero =>
    intro j k row hj hl hr
    have : shorter j (t.length + 1 : Nat) ≤ digits s t := shorter_log (by omega)
    enter [hl, show ¬ j < t.length + 1 by omega]
    exact ⟨row, rfl, ⟨hl, fun m hm => by rw [hr m (by omega), table_top _ _ _ hm]⟩, by omega⟩
  | succ n ih =>
    intro j k row hj hl hr
    have : shorter j (t.length + 1 : Nat) ≤ digits s t := shorter_log (by omega)
    have : longest j 1 (j + 1 : Nat) ≤ digits s t :=
      longest_log (by omega) (by omega) (by omega)
    have : (n + 1) * (15 + 2 * digits s t) = n * (15 + 2 * digits s t) + _ := Nat.succ_mul ..
    enter [hl, show j < t.length + 1 by omega]
    refine (ih (j + 1) _ _ (by omega) (by simpa using hl) fun m hm => ?_).mono
      fun _ u ⟨row, h1, h2, h3⟩ => ⟨row, h1, h2, by omega⟩
    by_cases e : m = j
    · subst e; exact List.getElem?_set_self (by omega)
    · rw [List.getElem?_set_ne (by omega)]; exact hr m (by omega)

/-- What one place of a row costs. -/
def perPlace (s t : List Nat) : Nat := 63 + 9 * digits s t

theorem fillRow_spec {K : Heap} {o i : Nat} {old : List Val} (hi : i < s.length) (hs : s[i] < 4)
    (ho : K[o]? = some old) (ht : K[1]? = some (nums t)) (hold : Row s t i old) (n : Nat) :
    ∀ (j k : Nat) (new : List Val), j + n = t.length → new.length = t.length + 1 →
    (∀ m ≤ j, new[m]? = some (.int (table s t (i + 1) m))) →
    Calls program 2 [.vec o, .vec K.length, .int s[i], .vec 1, .int j] ⟨K ++ [new], k⟩ fun _ u =>
      ∃ new, u.heap = K ++ [new] ∧ Row s t (i + 1) new ∧
        u.steps ≤ k + n * perPlace s t + digits s t + 7 := by
  induction n with
  | zero =>
    intro j k new hj hl hr
    have : shorter j t.length ≤ digits s t := shorter_log (by omega)
    enter [keep ht, show ¬ j < t.length by omega]
    exact ⟨new, rfl, ⟨hl, fun m hm => hr m (by omega)⟩, by omega⟩
  | succ n ih =>
    intro j k new hj hl hr
    have hj' : j < t.length := by omega
    have hc : shorter j t.length ≤ digits s t := shorter_log (by omega)
    have hc1 : longest j 1 (j + 1 : Nat) ≤ digits s t :=
      longest_log (by omega) (by omega) (by omega)
    have hc2 : shorter s[i] t[j] ≤ 1 := shorter_le (by omega)
    have hm : (n + 1) * perPlace s t = n * perPlace s t + (63 + 9 * digits s t) := Nat.succ_mul ..
    have le1 := table_le s t i j
    have le2 := table_le s t i (j + 1)
    have le3 := table_le s t (i + 1) j
    have hc3 : longest (table s t i (j + 1)) 1 (table s t i (j + 1) + 1 : Nat) ≤ digits s t :=
      longest_log (by omega) (by omega) (by omega)
    have hc4 : longest (table s t (i + 1) j) 1 (table s t (i + 1) j + 1 : Nat) ≤ digits s t :=
      longest_log (by omega) (by omega) (by omega)
    have hc5 : longest (table s t i j) 0 (table s t i j) ≤ digits s t :=
      longest_log (by omega) (by omega) (by omega)
    have hc6 : longest (table s t i j) 1 (table s t i j + 1 : Nat) ≤ digits s t :=
      longest_log (by omega) (by omega) (by omega)
    have small {x : Nat} (h : x ≤ s.length + t.length + 1) : x < 2 ^ (digits s t + 1) :=
      Nat.lt_of_le_of_lt h Nat.lt_log2_self
    have rule := table_succ s t i j hi hj'
    enter [keep ht, keep ho, hj', get_nums hj', hold.2 j (by omega), hold.2 (j + 1) (by omega),
      hr j (Nat.le_refl _)]
    split
    all_goals
      rename_i h
      first | rw [ite_eq_left h] at rule | rw [ite_eq_right h] at rule
      refine (smaller_spec _ _ (digits s t) _ (.inl (small (by omega)))).mono ?_
      rintro _ ⟨_, _⟩ ⟨rfl, rfl, h1⟩
      step
      refine (smaller_spec _ _ (digits s t) _ (.inl (small (by omega)))).mono ?_
      rintro _ ⟨_, _⟩ ⟨rfl, rfl, h2⟩
      step [hl, Nat.add_lt_add_iff_right, hj']
      refine (ih (j + 1) _ _ (by omega) (by simpa using hl) fun m hm => ?_).mono
        fun _ u ⟨new, h3, h4, h5⟩ => ⟨new, h3, h4, by simp only at h1 h2; omega⟩
      by_cases e : m = j + 1
      · subst e; rw [rule]; exact List.getElem?_set_self (by omega)
      · rw [List.getElem?_set_ne (by omega)]; exact hr m (by omega)

/-- What one row costs. -/
def perRow (s t : List Nat) : Nat := t.length * perPlace s t + t.length + 37 + 5 * digits s t

theorem rows_spec (hs : ∀ a ∈ s, a < 4) (n : Nat) : ∀ (i o k : Nat) (K : Heap) (old : List Val),
    i + n = s.length → K[0]? = some (nums s) → K[1]? = some (nums t) → K[o]? = some old →
    Row s t i old →
    Calls program 3 [.vec 0, .vec 1, .vec o, .int i] ⟨K, k⟩ fun v u =>
      v = .int (table s t s.length t.length) ∧ u.steps ≤ k + n * perRow s t + digits s t + 12 := by
  induction n with
  | zero =>
    intro i o k K old hi h0 h1 ho hold
    obtain rfl : i = s.length := by omega
    have : shorter s.length s.length ≤ digits s t := shorter_log (by omega)
    enter [h0, h1, ho, Nat.lt_irrefl, hold.2 _ (Nat.le_refl _)]
    omega
  | succ n ih =>
    intro i o k K old hi h0 h1 ho hold
    have hi' : i < s.length := by omega
    have hc : shorter i s.length ≤ digits s t := shorter_log (by omega)
    have hc1 : longest i 1 (i + 1 : Nat) ≤ digits s t :=
      longest_log (by omega) (by omega) (by omega)
    have hc2 : longest t.length 1 (t.length + 1 : Nat) ≤ digits s t :=
      longest_log (by omega) (by omega) (by omega)
    have hm : (n + 1) * perRow s t = n * perRow s t +
      (t.length * perPlace s t + t.length + 37 + 5 * digits s t) := Nat.succ_mul ..
    enter [h0, h1, hi', get_nums hi', keep h0]
    refine (fillRow_spec hi' (hs _ (List.getElem_mem hi')) ho h1 hold t.length 0 _ _ (by omega)
      (by simp) fun m hm => ?_).mono ?_
    · obtain rfl : m = 0 := by omega
      rw [table_left _ _ _ hi']; simp
    · rintro _ ⟨_, _⟩ ⟨new, rfl, hnew, h2⟩
      step
      exact (ih (i + 1) _ _ _ new (by omega) (keep h0 _) (keep h1 _) get_last hnew).mono
        fun v u ⟨h3, h4⟩ => ⟨h3, by simp only at h2; omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (hs : ∀ a ∈ s, a < 4) : program.Answers (args s t) fun d n =>
    Correct s t d ∧ n ≤ s.length * perRow s t + t.length * (16 + 2 * digits s t) + 45 +
      5 * digits s t := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_nats]
  have hc : longest t.length 1 (t.length + 1 : Nat) ≤ digits s t :=
    longest_log (by omega) (by omega) (by omega)
  have hm : (t.length + 1) * (15 + 2 * digits s t) = t.length * (15 + 2 * digits s t) + _ :=
    Nat.succ_mul ..
  have hm' : t.length * (16 + 2 * digits s t) = t.length * (15 + 2 * digits s t) + t.length := by
    rw [← Nat.mul_succ]; congr 1; omega
  show Calls program 4 [.vec 0, .vec 1] ⟨[nums s, nums t], 0⟩ _
  enter
  refine (countUp_spec (s := s) (t := t) [nums s, nums t] (t.length + 1) 0 _ _ (by omega) (by simp)
    (fun m h => absurd h (by omega))).mono ?_
  rintro _ ⟨_, _⟩ ⟨row, rfl, hrow, h1⟩
  step
  refine (rows_spec hs s.length 0 _ _ _ row (by omega) rfl rfl rfl hrow).mono fun v u ⟨h2, h3⟩ =>
    ⟨.int (table s t s.length t.length), h2, correct_table s t, ?_⟩
  simp only at h1; omega
end

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Site)

theorem sizedBy : SizedBy problem size 100 := sizedBy_length 100

theorem small (x : List Site) : ∀ a ∈ first x, a < 4 := by
  intro a h; obtain ⟨e, -, rfl⟩ := List.mem_map.mp h; exact e.1.isLt

theorem length_second (x : List Site) :
    (second x).length = (x.map fun e => (piece e).length).sum := List.length_flatMap

theorem length_second_le (x : List Site) : (second x).length ≤ 2 * x.length := by
  induction x with
  | nil => simp [second]
  | cons e x ih =>
    have : (piece e).length ≤ 2 := by unfold piece; split_ifs <;> simp
    simp only [second, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-! The bound on the steps has a part that is the same for every second strand, and a part for
each letter of it. On average the second strand is as long as the first. -/

/-- The part that is the same for every second strand, if the first has `n` letters. -/
def fixed (n : ℕ) : ℕ :=
  Lists.polyAt [45, 37] n + Lists.polyAt [5, 5] n * (3 * n + 1).log2

/-- The part for each letter of the second strand. -/
def perLetter (n : ℕ) : ℕ :=
  Lists.polyAt [16, 64] n + Lists.polyAt [2, 9] n * (3 * n + 1).log2

theorem bound (x : List Site) :
    (first x).length * perRow (first x) (second x) +
      (second x).length * (16 + 2 * digits (first x) (second x)) + 45 +
      5 * digits (first x) (second x) ≤ fixed x.length + (second x).length * perLetter x.length := by
  have hd : digits (first x) (second x) ≤ (3 * x.length + 1).log2 :=
    log2_mono (by have := length_second_le x; simp only [first, List.length_map]; omega)
  have hl : (first x).length = x.length := List.length_map _
  simp only [perRow, perPlace, hl, fixed, perLetter, Lists.polyAt]
  generalize digits (first x) (second x) = d at hd
  calc _ ≤ x.length * ((second x).length * (63 + 9 * (3 * x.length + 1).log2) +
        (second x).length + 37 + 5 * (3 * x.length + 1).log2) +
        (second x).length * (16 + 2 * (3 * x.length + 1).log2) + 45 +
        5 * (3 * x.length + 1).log2 := by gcongr
    _ = _ := by ring

/-- With the second strand as long as the first, the bound in one letter count. -/
theorem fixed_add (n : ℕ) : fixed n + n * perLetter n =
    Lists.polyAt [45, 53, 64] n + Lists.polyAt [5, 7, 9] n * (3 * n + 1).log2 := by
  simp only [fixed, perLetter, Lists.polyAt]; ring

theorem average : ∑' x, problem.dist x *
    ((fixed (size x) + (second x).length * perLetter (size x) : ℕ) : ℝ≥0∞) ≤ (3071761 : ℕ) := by
  have h2 := Lists.expect_sum 100 (fun e : Site => (piece e).length) 1 (by decide +kernel)
    fun n => (perLetter n : ℝ≥0∞)
  simp only [← length_second, one_mul] at h2
  calc _ = ∑' n, Lists.lengthMass 100 n * ((fixed n + n * perLetter n : ℕ) : ℝ≥0∞) := by
        push_cast
        simp only [mul_add, ENNReal.tsum_add]
        exact congrArg₂ (· + ·) (sizedBy fun n => (fixed n : ℝ≥0∞)) h2
    _ ≤ ∑' n, Lists.lengthMass 100 n *
          (Lists.polyAt (Lists.logP [45, 53, 64] [5, 7, 9] 3 1 9) n : ℝ≥0∞) / (2 ^ 9 : ℕ) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [mul_div_assoc]
        gcongr
        rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num)), fixed_add, mul_comm]
        exact_mod_cast Lists.le_logP _ _ 3 1 9 n
    _ ≤ (Lists.polyMean 100 (Lists.logP [45, 53, 64] [5, 7, 9] 3 1 9) : ℕ) / (2 ^ 9 : ℕ) := by
        simp only [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right]
        gcongr
        exact Lists.expect_polyAt_le 100 _
    _ ≤ _ := by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
        exact_mod_cast (by decide +kernel :
          Lists.polyMean 100 (Lists.logP [45, 53, 64] [5, 7, 9] 3 1 9) ≤ 3071761 * 2 ^ 9)

/-- The program takes at most 3,071,761 steps on average. -/
theorem certificate : Certified problem program 3071761 1 :=
  problem.certify program _ 3071761 1 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec (small x)).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, Nat.cast_le.mpr (h2.trans (bound x))⟩)
    (average.trans (by simp))

end Submission
