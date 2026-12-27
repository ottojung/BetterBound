import BetterBound.Entry
import BetterBound.Problems.EditDistance.Reference

/-!
# Problem `edit-distance`: the edit distance between two strands of DNA

* **Distribution:** the first strand has 100 letters on average: its length is n with
  probability (1/101) · (100/101)^n, and each letter is any of the four with equal chance. The
  second strand is the first with a few changes: each letter is kept with probability 13/16, and
  otherwise, with probability 1/16 each, replaced by a random letter, taken out, or followed by
  a random letter put in. An input gives each letter of the first strand a roll from 0 to 15 and
  a spare letter, which say what happens there (`second`).
* **Reference program:** works out the table of distances between the strands' first letters,
  one row at a time (`EditDistance/Reference.lean`).
-/

open scoped ENNReal

namespace BetterBound.Problems.EditDistance

/-- One letter of the first strand, its roll and its spare letter. -/
abbrev Site := Fin 4 × Fin 16 × Fin 4

/-- The first strand. -/
def first (x : List Site) : List ℕ := x.map fun e => e.1.val

/-- What a letter becomes: at roll 0 it is replaced by the spare letter, at roll 1 it is taken
out, at roll 2 the spare letter is put in after it, and otherwise it is kept. -/
def piece (e : Site) : List ℕ :=
  if e.2.1 = 0 then [e.2.2.val] else if e.2.1 = 1 then [] else if e.2.1 = 2 then
    [e.1.val, e.2.2.val] else [e.1.val]

/-- The second strand. -/
def second (x : List Site) : List ℕ := x.flatMap piece

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Site
  args x := args (first x) (second x)
  Correct x := Correct (first x) (second x)
  dist := Lists.geomUniform Site 100

theorem oneAnswer : problem.OneAnswer := by
  rintro x _ _ ⟨m, rfl, hm, hm'⟩ ⟨n, rfl, hn, hn'⟩
  rw [Nat.le_antisymm (hm' n hn) (hn' m hm)]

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

/-- The reference program takes at most 3,071,761 steps on average. -/
theorem reference_certified : Certified problem reference 3071761 1 :=
  problem.certify reference _ 3071761 1 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec (small x)).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, Nat.cast_le.mpr (h2.trans (bound x))⟩)
    (average.trans (by simp))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "edit-distance"
  title := "Edit distance between two strands of DNA"
  summary := "A strand of DNA is a vector of letters, and each letter is a whole number from \
    0 to 3, for A, C, G and T. The program takes two strands. It returns the fewest \
    single-letter changes that turn the first into the second, where a change puts in, takes \
    out or replaces one letter. The first strand has 100 letters on average: its length is n \
    with probability (1/101) * (100/101)^n, and its letters are random. The second is the first \
    with a few random changes: each letter is kept with probability 13/16, and otherwise, with \
    probability 1/16 each, replaced by a random letter, taken out, or followed by a random \
    letter put in. Two strands that this cannot give, such as (vector 0 1) and \
    (vector 3 3 3 3 3), never come up."
  budget := 2000000
  sample := [.nums [0, 3, 1], .nums [0, 1]]

end BetterBound.Problems.EditDistance
