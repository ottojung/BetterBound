import BetterBound.Distributions

/-!
# More distributions and score lemmas, for the catalog

* `Nats.geom m` is a distribution on whole numbers with mean `m`: n has the
  probability `Lists.lengthMass m n`, so each number is `m/(m+1)` times as
  likely as the one before it.
* `Sized.geomUniform m T` is a distribution on inputs of every size: the size n
  has the probability `Lists.lengthMass m n`, and all inputs `T n` of that size
  are equally likely. Lists, grids and maps are all of this kind.
* Lemmas that turn a bound on the running time, as a polynomial in the size,
  into a bound on the score. A cost of at most n^d has mean at most
  d! (m + 1)^d (`Nats.expect_pow`), because n^d ≤ d! C(n + d, d)
  (`pow_le_factorial_mul_choose`) and C(n + d, d) has mean exactly (m + 1)^d
  (`Lists.expect_choose`).
-/

open scoped ENNReal

namespace BetterBound

/-- n^d ≤ d! C(n + d, d), because d! C(n + d, d) = (n + 1)(n + 2)⋯(n + d). -/
theorem pow_le_factorial_mul_choose (n d : ℕ) : n ^ d ≤ d.factorial * (n + d).choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.add_one_mul_choose_eq (n + d) d
    have e : (n + (d + 1)).choose (d + 1) * (d + 1) = (n + d + 1) * (n + d).choose d := by
      rw [show n + (d + 1) = n + d + 1 by omega]; exact h.symm
    calc n ^ (d + 1) = n ^ d * n := pow_succ n d
      _ ≤ (d.factorial * (n + d).choose d) * (n + d + 1) := Nat.mul_le_mul ih (by omega)
      _ = (d + 1).factorial * (n + (d + 1)).choose (d + 1) := by
        rw [Nat.factorial_succ]
        calc d.factorial * (n + d).choose d * (n + d + 1)
            = d.factorial * ((n + d + 1) * (n + d).choose d) := by ring
          _ = d.factorial * ((n + (d + 1)).choose (d + 1) * (d + 1)) := by rw [e]
          _ = (d + 1) * d.factorial * (n + (d + 1)).choose (d + 1) := by ring

/-- (n + 1)^d ≤ d! C(n + d, d) as well, because d! C(n + d, d) = (n + 1)⋯(n + d). -/
theorem succ_pow_le_factorial_mul_choose (n d : ℕ) :
    (n + 1) ^ d ≤ d.factorial * (n + d).choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.add_one_mul_choose_eq (n + d) d
    have e : (n + (d + 1)).choose (d + 1) * (d + 1) = (n + d + 1) * (n + d).choose d := by
      rw [show n + (d + 1) = n + d + 1 by omega]; exact h.symm
    calc (n + 1) ^ (d + 1) = (n + 1) ^ d * (n + 1) := pow_succ _ d
      _ ≤ (d.factorial * (n + d).choose d) * (n + d + 1) := Nat.mul_le_mul ih (by omega)
      _ = (d + 1).factorial * (n + (d + 1)).choose (d + 1) := by
        rw [Nat.factorial_succ]
        calc d.factorial * (n + d).choose d * (n + d + 1)
            = d.factorial * ((n + d + 1) * (n + d).choose d) := by ring
          _ = d.factorial * ((n + (d + 1)).choose (d + 1) * (d + 1)) := by rw [e]
          _ = (d + 1) * d.factorial * (n + (d + 1)).choose (d + 1) := by ring

/-- Everything a certificate needs, from runs that halt correctly within a cost
`g`, and a bound on the mean of `g`. Each problem's own `certify` lemma uses
it. -/
theorem certify_of_bound (P : Problem) (p : Scheme.Program) (g : P.Input → ℝ≥0∞) (num den : ℕ)
    (hvalid : p.valid = true) (hsize : p.code.byteSize ≤ P.sizeCap) (hbeh : P.Behaves p.code)
    (h : ∀ x, ∃ f, (run p.code f (P.init x)).status = .halted ∧
      ((run p.code f (P.init x)).steps : ℝ≥0∞) ≤ g x ∧ P.Correct x (run p.code f (P.init x)))
    (hg : ∑' x, P.dist x * g x ≤ (num : ℝ≥0∞) / den) : Certified P p num den where
  valid := hvalid
  size := hsize
  correct := by
    intro x
    obtain ⟨f, hh, -, hc⟩ := h x
    exact ⟨_, final_eq hh, hc⟩
  behaves := hbeh
  score := by
    refine le_trans (Problem.score_le_of_time_le P p.code g fun x => ?_) hg
    obtain ⟨f, hh, hs, -⟩ := h x
    rw [time_eq hh]
    exact hs

namespace Lists

/-- Under `lengthMass m`, C(n + d, d) has mean exactly (m + 1)^d. -/
theorem expect_choose (m d : ℕ) :
    ∑' n, lengthMass m n * (((n + d).choose d : ℕ) : ℝ≥0∞) = ((m + 1) ^ d : ℕ) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hr0 : 0 ≤ (m : ℝ) / (m + 1) := by positivity
  have hr1 : (m : ℝ) / (m + 1) < 1 := by rw [div_lt_one hm]; linarith
  have hr : ‖(m : ℝ) / (m + 1)‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hC := (hasSum_choose_mul_geometric_of_norm_lt_one d hr).mul_left (m + 1 : ℝ)⁻¹
  have hw : ∀ n : ℕ, 0 ≤ (m + 1 : ℝ)⁻¹ * ((m : ℝ) / (m + 1)) ^ n :=
    fun n => mul_nonneg (by positivity) (pow_nonneg hr0 n)
  have hterm : ∀ n : ℕ, lengthMass m n * (((n + d).choose d : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * (((n + d).choose d : ℕ) * ((m : ℝ) / (m + 1)) ^ n)) := by
    intro n
    rw [lengthMass, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (hw n)]
    congr 1
    ring
  have hnn : ∀ n : ℕ, 0 ≤ (m + 1 : ℝ)⁻¹ * (((n + d).choose d : ℕ) * ((m : ℝ) / (m + 1)) ^ n) :=
    fun n => mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg hr0 n))
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg hnn hC.summable, hC.tsum_eq,
    ← ENNReal.ofReal_natCast]
  congr 1
  have h1r : 1 - (m : ℝ) / (m + 1) = (m + 1 : ℝ)⁻¹ := by field_simp; ring
  rw [h1r, inv_pow, one_div, inv_inv, pow_succ]
  push_cast
  rw [mul_comm, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]

/-- Under `lengthMass m`, n^d has mean at most d! (m + 1)^d. -/
theorem expect_pow_le (m d : ℕ) :
    ∑' n, lengthMass m n * ((n : ℝ≥0∞) ^ d) ≤ ((d.factorial * (m + 1) ^ d : ℕ) : ℝ≥0∞) := by
  calc ∑' n, lengthMass m n * ((n : ℝ≥0∞) ^ d)
      ≤ ∑' n, lengthMass m n * ((d.factorial : ℝ≥0∞) * (((n + d).choose d : ℕ) : ℝ≥0∞)) :=
        ENNReal.tsum_le_tsum fun n => by
          gcongr
          exact_mod_cast pow_le_factorial_mul_choose n d
    _ = (d.factorial : ℝ≥0∞) * ∑' n, lengthMass m n * (((n + d).choose d : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.tsum_mul_left]; congr 1; funext n; ring
    _ = _ := by rw [expect_choose]; push_cast; ring

/-- The bound on the mean of a polynomial with coefficients `cs`, lowest first:
the coefficient of n^d times d! (m + 1)^d, summed over d. -/
def polyMean (m : ℕ) (cs : List ℕ) : ℕ :=
  ((List.range cs.length).map fun d => cs.getD d 0 * (d.factorial * (m + 1) ^ d)).sum

/-- A polynomial with coefficients `cs`, lowest first. -/
def polyAt (cs : List ℕ) (n : ℕ) : ℕ :=
  ((List.range cs.length).map fun d => cs.getD d 0 * n ^ d).sum

theorem expect_polyAt_le (m : ℕ) (cs : List ℕ) :
    ∑' n, lengthMass m n * ((polyAt cs n : ℕ) : ℝ≥0∞) ≤ (polyMean m cs : ℝ≥0∞) := by
  unfold polyAt polyMean
  induction (List.range cs.length) with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    rw [ENNReal.tsum_add]
    gcongr
    · calc ∑' n, lengthMass m n * (((cs.getD d 0 * n ^ d : ℕ)) : ℝ≥0∞)
          = (cs.getD d 0 : ℝ≥0∞) * ∑' n, lengthMass m n * ((n : ℝ≥0∞) ^ d) := by
            rw [← ENNReal.tsum_mul_left]; congr 1; funext n; push_cast; ring
        _ ≤ (cs.getD d 0 : ℝ≥0∞) * ((d.factorial * (m + 1) ^ d : ℕ) : ℝ≥0∞) := by
            gcongr; exact expect_pow_le m d
        _ = _ := by push_cast; ring

/-- The same bound holds for the polynomial at n + 1. -/
theorem expect_polyAt_succ_le (m : ℕ) (cs : List ℕ) :
    ∑' n, lengthMass m n * ((polyAt cs (n + 1) : ℕ) : ℝ≥0∞) ≤ (polyMean m cs : ℝ≥0∞) := by
  unfold polyAt polyMean
  induction (List.range cs.length) with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    rw [ENNReal.tsum_add]
    gcongr
    calc ∑' n, lengthMass m n * (((cs.getD d 0 * (n + 1) ^ d : ℕ)) : ℝ≥0∞)
        ≤ ∑' n, lengthMass m n * (((cs.getD d 0 * (d.factorial * (n + d).choose d) : ℕ)) : ℝ≥0∞) :=
          ENNReal.tsum_le_tsum fun n => by
            gcongr
            exact succ_pow_le_factorial_mul_choose n d
      _ = ((cs.getD d 0 * d.factorial : ℕ) : ℝ≥0∞) *
            ∑' n, lengthMass m n * (((n + d).choose d : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]; congr 1; funext n; push_cast; ring
      _ = _ := by rw [expect_choose]; push_cast; ring

/-- Lists whose length has mean `m`: a cost of at most the polynomial `cs` in
the length has mean at most `polyMean m cs`. -/
theorem expect_poly_le {α : Type} [Fintype α] [Nonempty α] (m : ℕ) (g : List α → ℝ≥0∞)
    (cs : List ℕ) (h : ∀ l, g l ≤ polyAt cs l.length) :
    ∑' l, geomUniform α m l * g l ≤ (polyMean m cs : ℝ≥0∞) := by
  calc ∑' l, geomUniform α m l * g l
      ≤ ∑' l, geomUniform α m l * ((polyAt cs l.length : ℕ) : ℝ≥0∞) :=
        ENNReal.tsum_le_tsum fun l => by gcongr; exact h l
    _ = ∑' n : ℕ, lengthMass m n * ((polyAt cs n : ℕ) : ℝ≥0∞) :=
        expect_length α m (fun n => ((polyAt cs n : ℕ) : ℝ≥0∞))
    _ ≤ _ := expect_polyAt_le m cs

end Lists

/-! ## Whole numbers -/

namespace Nats

/-- Whole numbers with mean `m`: n has probability `(1/(m+1)) · (m/(m+1))^n`. -/
noncomputable def geom (m : ℕ) : PMF ℕ :=
  ⟨fun n => Lists.lengthMass m n, by
    have := ENNReal.summable.hasSum (f := fun n => Lists.lengthMass m n)
    rwa [Lists.tsum_lengthMass] at this⟩

@[simp] theorem geom_apply (m n : ℕ) : geom m n = Lists.lengthMass m n := rfl

/-- A cost of at most `(a n + b) / d` has mean at most `(a m + b) / d`. -/
theorem expect_linear_le (m : ℕ) (g : ℕ → ℝ≥0∞) (a b d : ℕ)
    (h : ∀ n, (d : ℝ≥0∞) * g n ≤ a * n + b) (hd : 0 < d) :
    ∑' n, geom m n * g n ≤ ((a * m + b : ℕ) : ℝ≥0∞) / d := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hdt : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  rw [ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt), mul_comm, ← ENNReal.tsum_mul_left]
  calc ∑' n, (d : ℝ≥0∞) * (geom m n * g n)
      = ∑' n, geom m n * ((d : ℝ≥0∞) * g n) := by congr 1; funext n; ring
    _ ≤ ∑' n, Lists.lengthMass m n * ((0 : ℝ≥0∞) * n * n + a * n + b) :=
        ENNReal.tsum_le_tsum fun n => by simp only [geom_apply, zero_mul, zero_add]; gcongr; exact h n
    _ = _ := by
        have e := Lists.expect_poly m 0 a b
        simp only [Nat.cast_zero, zero_mul, zero_add] at e ⊢
        rw [e]

/-- A cost of at most the polynomial `cs` in n has mean at most `polyMean m cs`. -/
theorem expect_poly_le (m : ℕ) (g : ℕ → ℝ≥0∞) (cs : List ℕ)
    (h : ∀ n, g n ≤ Lists.polyAt cs n) :
    ∑' n, geom m n * g n ≤ (Lists.polyMean m cs : ℝ≥0∞) :=
  le_trans (ENNReal.tsum_le_tsum fun n => by simp only [geom_apply]; gcongr; exact h n)
    (Lists.expect_polyAt_le m cs)

/-- The same for a polynomial in n + 1, for problems whose input `x` stands for
the number `x + 1`. -/
theorem expect_poly_succ_le (m : ℕ) (g : ℕ → ℝ≥0∞) (cs : List ℕ)
    (h : ∀ n, g n ≤ Lists.polyAt cs (n + 1)) :
    ∑' n, geom m n * g n ≤ (Lists.polyMean m cs : ℝ≥0∞) :=
  le_trans (ENNReal.tsum_le_tsum fun n => by simp only [geom_apply]; gcongr; exact h n)
    (Lists.expect_polyAt_succ_le m cs)

end Nats

/-! ## Finitely many inputs -/

/-- Every element of a finite type is equally likely. -/
noncomputable def uniform (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _))

theorem uniform_apply (α : Type) [Fintype α] [Nonempty α] (x : α) :
    uniform α x = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

/-! ## Inputs of every size -/

namespace Sized

variable (T : ℕ → Type) [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]

/-- The probability of one input of size n. -/
noncomputable def mass (m n : ℕ) : ℝ≥0∞ := Lists.lengthMass m n * (Fintype.card (T n) : ℝ≥0∞)⁻¹

theorem card_mul_mass (m n : ℕ) : (Fintype.card (T n) : ℝ≥0∞) * mass T m n = Lists.lengthMass m n := by
  have hk0 : (Fintype.card (T n) : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hkt : (Fintype.card (T n) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [mass, mul_comm (Lists.lengthMass m n), ← mul_assoc, ENNReal.mul_inv_cancel hk0 hkt, one_mul]

theorem tsum_size (m : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' x : (Σ n, T n), mass T m x.1 * f x.1 = ∑' n, Lists.lengthMass m n * f n := by
  rw [ENNReal.tsum_sigma']
  congr 1
  funext n
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, card_mul_mass]

/-- Inputs of every size: the size n has probability `Lists.lengthMass m n`,
and all inputs of that size are equally likely. -/
noncomputable def geomUniform (m : ℕ) : PMF (Σ n, T n) :=
  ⟨fun x => mass T m x.1, by
    have := ENNReal.summable.hasSum (f := fun x : (Σ n, T n) => mass T m x.1)
    have h := tsum_size T m (fun _ => 1)
    simp only [mul_one] at h
    rwa [h, Lists.tsum_lengthMass] at this⟩

@[simp] theorem geomUniform_apply (m : ℕ) (x : Σ n, T n) : geomUniform T m x = mass T m x.1 := rfl

/-- A cost bounded by a function of the size alone has the mean of that bound. -/
theorem expect_le (m : ℕ) (g : (Σ n, T n) → ℝ≥0∞) (h : ℕ → ℝ≥0∞) (hg : ∀ x, g x ≤ h x.1) :
    ∑' x, geomUniform T m x * g x ≤ ∑' n, Lists.lengthMass m n * h n := by
  rw [← tsum_size T m h]
  exact ENNReal.tsum_le_tsum fun x => by simp only [geomUniform_apply]; gcongr; exact hg x

theorem expect_poly_le (m : ℕ) (g : (Σ n, T n) → ℝ≥0∞) (cs : List ℕ)
    (hg : ∀ x, g x ≤ Lists.polyAt cs x.1) :
    ∑' x, geomUniform T m x * g x ≤ (Lists.polyMean m cs : ℝ≥0∞) :=
  le_trans (expect_le T m g _ hg) (Lists.expect_polyAt_le m cs)

theorem expect_poly_succ_le (m : ℕ) (g : (Σ n, T n) → ℝ≥0∞) (cs : List ℕ)
    (hg : ∀ x, g x ≤ Lists.polyAt cs (x.1 + 1)) :
    ∑' x, geomUniform T m x * g x ≤ (Lists.polyMean m cs : ℝ≥0∞) :=
  le_trans (expect_le T m g _ hg) (Lists.expect_polyAt_succ_le m cs)

end Sized

end BetterBound
