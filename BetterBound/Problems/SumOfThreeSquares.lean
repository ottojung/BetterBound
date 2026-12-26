import BetterBound.Entry
import BetterBound.Problems.SumOfThreeSquares.Reference

/-!
# Problem `sum-of-three-squares`: is this number the sum of three squares?

* **Distribution:** n has probability (1/1,000,000,001) · (1,000,000,000/1,000,000,001)^n, and
  its mean is 1,000,000,000.
* **Reference program:** tries every two squares that fit, and sees whether the rest is a square
  (`SumOfThreeSquares/Reference.lean`).

The three loops together take as many rounds as there are points with whole coordinates, 0 or
more, in a ball whose radius is the root of n, a little more than an eighth of its volume.
-/

namespace BetterBound.Problems.SumOfThreeSquares

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000000000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id (α := ℕ)

theorem sizedBy : SizedBy problem size 1000000000 := sizedBy_nat 1000000000

/-! ## The average -/

/-- If `f` is below a line, its sum over what the squares leave is below an integral: that of
`a (x² - e²) + b` over e. -/
theorem walk_le {f : ℕ → ℕ} {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hf : ∀ r : ℕ, (r : ℝ) ≤ x ^ 2 → (f r : ℝ) ≤ a * r + b) (l : ℕ) :
    ∀ c : ℕ, (l : ℝ) + c ^ 2 = x ^ 2 →
      (walk f l c : ℝ) ≤ a * (l + 2 / 3 * x ^ 3 - x ^ 2 * c + c ^ 3 / 3) + b * (x - c + 1) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro c hl
    have h1 := hf l (by nlinarith [sq_nonneg (c : ℝ)])
    have hc : (0 : ℝ) ≤ c := c.cast_nonneg
    have hcx : (c : ℝ) ≤ x := abs_le_of_sq_le_sq' (by nlinarith [l.cast_nonneg (α := ℝ)]) hx |>.2
    rw [walk]
    split_ifs with h
    · have hl' : ((l - (2 * c + 1) : ℕ) : ℝ) = l - (2 * c + 1) := by
        rw [Nat.cast_sub h]; push_cast; ring
      have h2 := ih (l - (2 * c + 1)) (by omega) (c + 1) (by rw [hl']; push_cast; linarith)
      rw [hl'] at h2
      push_cast at h2 ⊢
      rw [← hl] at h2 ⊢
      nlinarith [mul_nonneg ha hc]
    · push_cast
      have h2 : 0 ≤ a * ((x - c) ^ 2 * (2 * x + c) / 3) := by positivity
      have h3 : 0 ≤ b * (x - c) := mul_nonneg hb (by linarith)
      nlinarith

/-- The same from the first square on. -/
theorem walk_all_le {f : ℕ → ℕ} {a b : ℝ} (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ r : ℕ, r ≤ n → (f r : ℝ) ≤ a * r + b) :
    (walk f n 0 : ℝ) ≤ a * (√n ^ 2 + 2 / 3 * √n ^ 3) + b * (√n + 1) := by
  have hn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n.cast_nonneg
  have := walk_le ha hb (Real.sqrt_nonneg n)
    (fun r hr => hf r (by rw [hn] at hr; exact_mod_cast hr)) n 0 (by simp [hn])
  simpa [hn] using this

theorem costOne_le (N r : ℕ) : (costOne N r : ℝ) ≤ outer N + inner N * (√r + 1) := by
  have := walk_all_le (f := fun _ => inner N) (a := 0) (b := inner N) r le_rfl (Nat.cast_nonneg _)
    (by simp)
  simp only [costOne]; push_cast; linarith

/-- The root is below the line that touches it at 0.64 r. -/
theorem costTwo_le (N r : ℕ) : (costTwo N r : ℝ) ≤
    inner N * (49 / 60 * √r ^ 2 + 81 / 40 * √r + 1) + outer N * (√r + 2) := by
  have hA : (0 : ℝ) ≤ inner N := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ outer N := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [costTwo, walk]; simp [costOne, walk]; linarith
  · have hy : (0 : ℝ) < √r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
    generalize hyy : √(r : ℝ) = y at hy ⊢
    have := walk_all_le (f := costOne N) (a := 5 * inner N / (8 * y))
      (b := outer N + inner N + 2 / 5 * inner N * y) r (by positivity) (by positivity) (by
        intro s _
        refine le_trans (costOne_le N s) ?_
        have hs : √(s : ℝ) ^ 2 = s := Real.sq_sqrt s.cast_nonneg
        have h1 : √(s : ℝ) ≤ 5 / (8 * y) * s + 2 / 5 * y := by
          generalize √(s : ℝ) = z at hs
          rw [← hs, ← sub_nonneg]
          have : 5 / (8 * y) * z ^ 2 + 2 / 5 * y - z = 5 * (z - 4 / 5 * y) ^ 2 / (8 * y) := by
            field_simp; ring
          rw [this]; positivity
        have := mul_le_mul_of_nonneg_left h1 hA
        calc _ ≤ outer N + inner N * (5 / (8 * y) * s + 2 / 5 * y) + (inner N : ℝ) := by linarith
          _ = _ := by ring)
    rw [hyy] at this
    have e : 5 * (inner N : ℝ) / (8 * y) * (y ^ 2 + 2 / 3 * y ^ 3) =
        inner N * (5 / 8 * y + 5 / 12 * y ^ 2) := by field_simp; ring
    rw [e] at this
    simp only [costTwo]; push_cast; nlinarith

/-- What the whole program costs, in powers of the root of n. -/
theorem walk_two_le (n : ℕ) : (walk (costTwo n) n 0 : ℝ) ≤
    inner n * (49 / 90 * √n ^ 3 + 341 / 120 * √n ^ 2 + 121 / 40 * √n + 1) +
      outer n * (√n + 1) * (√n + 2) := by
  have hA : (0 : ℝ) ≤ inner n := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ outer n := Nat.cast_nonneg _
  have := walk_all_le (f := costTwo n) (a := 49 / 60 * inner n)
    (b := inner n * (81 / 40 * √n + 1) + outer n * (√n + 2)) n (by positivity) (by positivity) (by
      intro r hr
      have h1 : √(r : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hr)
      have hr : √(r : ℝ) ^ 2 = r := Real.sq_sqrt r.cast_nonneg
      calc _ ≤ _ := costTwo_le n r
        _ ≤ inner n * (49 / 60 * √r ^ 2 + 81 / 40 * √n + 1) + outer n * (√n + 2) := by gcongr
        _ = _ := by rw [hr]; ring)
  refine le_trans this (le_of_eq ?_)
  ring

/-- 16,200,000 times the program's bound, as polynomials in n and the logarithm of n. -/
theorem bound (n : ℕ) : 16200000 * (walk (costTwo n) n 0 + 6) ≤
    Lists.polyAt [1109700000, 2483460000000, 1225] n +
      Lists.polyAt [89100000, 297950400000, 147] n * (1 * n + 0).log2 +
        Lists.polyAt [] n * (1 * n + 0).log2 ^ 2 := by
  have h1 := walk_two_le n
  have hn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n.cast_nonneg
  have hx := Real.sqrt_nonneg (n : ℝ)
  have hx1 : √(n : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hi : (inner n : ℝ) ≤ (25 + 3 * n.log2) / 2 := by
    have : 2 * inner n ≤ 25 + 3 * n.log2 := by unfold inner; omega
    have : (2 : ℝ) * inner n ≤ 25 + 3 * n.log2 := by exact_mod_cast this
    linarith
  have ho : (outer n : ℝ) = 25 + 2 * n.log2 := by unfold outer; push_cast; ring
  have h3 : √(n : ℝ) ^ 3 ≤ n * (n + 45000 ^ 2) / 90000 := by
    have : √(n : ℝ) ≤ (n + 45000 ^ 2) / 90000 := by nlinarith [sq_nonneg (√(n : ℝ) - 45000)]
    calc √(n : ℝ) ^ 3 = n * √n := by rw [pow_succ, hn]
      _ ≤ n * ((n + 45000 ^ 2) / 90000) := by gcongr
      _ = _ := by ring
  have h4 : (walk (costTwo n) n 0 : ℝ) ≤
      (25 + 3 * n.log2) / 2 * (49 / 90 * (n * (n + 45000 ^ 2) / 90000) + 6 * n + 1) +
        (25 + 2 * n.log2) * (4 * n + 2) := by
    refine le_trans h1 (add_le_add ?_ ?_)
    · refine mul_le_mul hi ?_ (by positivity) (by positivity)
      rw [hn]; linarith
    · rw [ho, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
  have h5 : (16200000 * (walk (costTwo n) n 0 + 6) : ℝ) ≤
      1109700000 + n * (2483460000000 + n * 1225) +
        (89100000 + n * (297950400000 + n * 147)) * n.log2 := by
    linarith
  simp only [Lists.polyAt, one_mul, add_zero, mul_zero, zero_mul]
  exact_mod_cast h5

/-- The reference program takes at most 1,443,220,567,657,460 steps on average. -/
theorem reference_certified : Certified problem reference 1443220567657460 1 :=
  sizedBy.certify_sq 16200000 [1109700000, 2483460000000, 1225] [89100000, 297950400000, 147] []
    1 0 31 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left _ h2) (bound x)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sum-of-three-squares"
  title := "Is this number a sum of three squares?"
  summary := "The program takes a whole number n, 0 or more. It returns #t if n = a * a + \
    b * b + c * c for some whole numbers a, b and c, and #f otherwise. Zero is allowed, so \
    5 = 4 + 1 + 0 counts. The mean of n is 1,000,000,000: n has probability \
    (1/1000000001) * (1000000000/1000000001)^n."
  budget := 2000000
  sample := [.int 14]

end BetterBound.Problems.SumOfThreeSquares
