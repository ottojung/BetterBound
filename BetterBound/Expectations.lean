import BetterBound.Distributions
import BetterBound.Polynomials
import BetterBound.Rules

/-!
# More distributions, and means

* `Nats.geom m` is a distribution on whole numbers with mean `m`: n has the
  probability `Lists.lengthMass m n`, so each number is `m/(m+1)` times as
  likely as the one before it.
* `Sized.geomUniform T m` is a distribution on inputs of every size: the size n
  has the probability `Lists.lengthMass m n`, and all inputs `T n` of that size
  are equally likely. Grids and maps are of this kind.
* `uniform α` makes all inputs of a finite type equally likely.
* `Lists.expect_polyAt_le` bounds the mean of a polynomial in the size. The mean of
  n^d is at most d! (m + 1)^d, because n^d ≤ d! C(n + d, d)
  (`pow_le_factorial_mul_choose`) and C(n + d, d) has mean exactly (m + 1)^d
  (`Lists.expect_choose`). `Lists.le_logP` turns a logarithm in a bound into a line.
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

theorem factorial_eq : ∀ d, factorial d = d.factorial
  | 0 => rfl
  | d + 1 => by rw [factorial, factorial_eq d, Nat.factorial_succ]

theorem expect_powMean_le (m d : ℕ) :
    ∑' n, lengthMass m n * ((n : ℝ≥0∞) ^ d) ≤ (powMean m d : ℕ) := by
  unfold powMean
  split
  · simpa using (expect_poly m 0 0 1).le
  · simpa using (expect_poly m 0 1 0).le
  · refine le_trans (le_of_eq ?_) ((expect_poly m 1 0 0).trans (by simp)).le
    congr 1; funext n; push_cast; ring
  · rw [factorial_eq]; exact expect_pow_le m d

theorem expect_from_le (m : ℕ) : ∀ (cs : List ℕ) (d : ℕ),
    ∑' n, lengthMass m n * ((n ^ d * polyAt cs n : ℕ) : ℝ≥0∞) ≤ (meanFrom m d cs : ℕ)
  | [], d => by simp [polyAt, meanFrom]
  | c :: cs, d => by
    have h := expect_from_le m cs (d + 1)
    simp only [meanFrom, polyAt, Nat.cast_add]
    calc ∑' n, lengthMass m n * ((n ^ d * (c + n * polyAt cs n) : ℕ) : ℝ≥0∞)
        = (c : ℝ≥0∞) * ∑' n, lengthMass m n * ((n : ℝ≥0∞) ^ d) +
            ∑' n, lengthMass m n * ((n ^ (d + 1) * polyAt cs n : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          congr 1; funext n; push_cast; ring
      _ ≤ (c : ℝ≥0∞) * (powMean m d : ℕ) + (meanFrom m (d + 1) cs : ℕ) := by
          gcongr
          exact expect_powMean_le m d
      _ = _ := by push_cast; ring

theorem expect_polyAt_le (m : ℕ) (cs : List ℕ) :
    ∑' n, lengthMass m n * ((polyAt cs n : ℕ) : ℝ≥0∞) ≤ (polyMean m cs : ℕ) := by
  simpa [polyMean] using expect_from_le m cs 0

/-! ### Sums over a random list -/

/-- If the numbers `w a` have mean `c`, then all of them together, over every list of
length n, have mean `c * n`. -/
theorem sum_vector_sum {α : Type} [Fintype α] (w : α → ℕ) (c : ℕ)
    (hw : ∑ a, w a = c * Fintype.card α) (n : ℕ) :
    ∑ v : List.Vector α n, (v.toList.map w).sum = Fintype.card α ^ n * (c * n) := by
  have fns : ∀ n, ∑ v : Fin n → α, ∑ i, w (v i) = Fintype.card α ^ n * (c * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ih, smul_eq_mul,
        ← Finset.mul_sum, hw, Fintype.card_fun, Fintype.card_fin]
      ring
  rw [← fns n, ← (Equiv.vectorEquivFin α n).sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Equiv.vectorEquivFin, List.Vector.get_eq_get_toList]

/-- The mean of a sum over the elements of a random list, times any function of its length. -/
theorem expect_sum {α : Type} [Fintype α] [Nonempty α] (m : ℕ) (w : α → ℕ) (c : ℕ)
    (hw : ∑ a, w a = c * Fintype.card α) (f : ℕ → ℝ≥0∞) :
    ∑' l, geomUniform α m l * (((l.map w).sum : ℕ) * f l.length) =
      ∑' n, lengthMass m n * ((c * n : ℕ) * f n) := by
  rw [tsum_by_length]
  congr 1
  funext n
  have h : ∀ v : List.Vector α n, geomUniform α m v.toList *
      (((v.toList.map w).sum : ℕ) * f v.toList.length) =
        mass α m n * f n * ((v.toList.map w).sum : ℕ) := fun v => by
    rw [geomUniform_apply, List.Vector.toList_length]; ring
  rw [Finset.sum_congr rfl fun v _ => h v, ← Finset.mul_sum, ← Nat.cast_sum,
    sum_vector_sum w c hw, ← card_pow_mul_mass α m n]
  push_cast; ring

/-! ### Polynomials -/

theorem polyAt_addP (n : ℕ) : ∀ cs ds, polyAt (addP cs ds) n = polyAt cs n + polyAt ds n
  | [], ds => by simp [addP, polyAt]
  | c :: cs, [] => by simp [addP, polyAt]
  | c :: cs, d :: ds => by simp only [addP, polyAt, polyAt_addP n cs ds]; ring

theorem polyAt_scaleP (k n : ℕ) : ∀ cs, polyAt (scaleP k cs) n = k * polyAt cs n
  | [] => by simp [scaleP, polyAt]
  | c :: cs => by
    have := polyAt_scaleP k n cs
    simp only [scaleP, List.map_cons, polyAt] at this ⊢; rw [this]; ring

theorem polyAt_succP (n : ℕ) : ∀ cs, polyAt (succP cs) n = polyAt cs (n + 1)
  | [] => rfl
  | c :: cs => by simp only [succP, polyAt_addP, polyAt, polyAt_succP n cs]; ring

theorem logsAt_succP (n l : ℕ) : ∀ css, logsAt (css.map succP) n l = logsAt css (n + 1) l
  | [] => rfl
  | cs :: css => by
    simp only [List.map_cons, logsAt, polyAt_succP, logsAt_succP n l css]

theorem le_logP (cs ds : List ℕ) (a b k n : ℕ) :
    2 ^ k * (polyAt cs n + polyAt ds n * (a * n + b).log2) ≤ polyAt (logP cs ds a b k) n := by
  have h := Nat.mul_le_mul_left (polyAt ds n) (log2_le_line k (a * n + b))
  simp only [logP, polyAt_addP, polyAt_scaleP, polyAt]
  calc _ = 2 ^ k * polyAt cs n + polyAt ds n * (2 ^ k * (a * n + b).log2) := by ring
    _ ≤ 2 ^ k * polyAt cs n + polyAt ds n * (2 ^ k * (k - 1) + (a * n + b)) := by gcongr
    _ = _ := by ring

theorem le_logsP (a b k n : ℕ) : ∀ css : List (List ℕ),
    2 ^ (k * css.length) * logsAt css n (a * n + b).log2 ≤ polyAt (logsP a b k css) n
  | [] => by simp [logsAt]
  | cs :: css => by
    refine le_trans (le_of_eq_of_le ?_ (Nat.mul_le_mul_left (2 ^ k)
      (Nat.add_le_add_left (Nat.mul_le_mul_right (a * n + b).log2 (le_logsP a b k n css)) _)))
      (le_logP (scaleP (2 ^ (k * css.length)) cs) (logsP a b k css) a b k n)
    rw [polyAt_scaleP, logsAt, List.length_cons, Nat.mul_succ, Nat.pow_add]; ring

/-- `le_logP` for means: the mean of `cs + ds * log2 (a n + b)`, as in `SizedBy.certify`. -/
theorem expect_log_le (m : ℕ) (cs ds : List ℕ) (a b k : ℕ) {num den : ℕ}
    (h : 0 < den ∧ polyMean m (logP cs ds a b k) * den ≤ num * 2 ^ k) :
    ∑' n, lengthMass m n * ((polyAt cs n + polyAt ds n * (a * n + b).log2 : ℕ) : ℝ≥0∞) ≤
      (num : ℝ≥0∞) / den := by
  have hd : (den : ℝ≥0∞) ≠ 0 := by exact_mod_cast h.1.ne'
  have hk : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos k).ne'
  rw [ENNReal.le_div_iff_mul_le (.inl hd) (.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.mul_le_mul_iff_right hk (ENNReal.natCast_ne_top _)]
  calc ((2 ^ k : ℕ) : ℝ≥0∞) * ((∑' n, lengthMass m n *
          ((polyAt cs n + polyAt ds n * (a * n + b).log2 : ℕ) : ℝ≥0∞)) * den)
      = (∑' n, lengthMass m n *
          ((2 ^ k * (polyAt cs n + polyAt ds n * (a * n + b).log2) : ℕ) : ℝ≥0∞)) * den := by
        rw [← mul_assoc, ← ENNReal.tsum_mul_left]
        congr 2; funext n; push_cast; ring
    _ ≤ (∑' n, lengthMass m n * ((polyAt (logP cs ds a b k) n : ℕ) : ℝ≥0∞)) * den := by
        gcongr with n; exact le_logP cs ds a b k n
    _ ≤ (polyMean m (logP cs ds a b k) : ℕ) * den := by gcongr; exact expect_polyAt_le m _
    _ ≤ ((2 ^ k : ℕ) : ℝ≥0∞) * num := by rw [mul_comm _ (num : ℝ≥0∞)]; exact_mod_cast h.2

/-! ### Programs that stop early

A bound on the steps for the worst list of each length can be far above the mean, if a
program stops at the first element that settles the question. These work with the mean over
all lists of one length. -/

section
variable (α : Type) [Fintype α]

/-- A list of n + 1 elements is its first element and the n others. -/
def consEquiv (n : ℕ) : α × List.Vector α n ≃ List.Vector α (n + 1) where
  toFun p := p.1 ::ᵥ p.2
  invFun v := (v.head, v.tail)
  left_inv p := by simp
  right_inv v := by simp

/-- `g` is what going through a list costs: an element `c` costs `k c`, and the rest of the
list is only looked at if `go c`. If `B` is enough for one element and, where it goes on, for
the rest, then `B` is enough for lists of every length, on average. -/
theorem sum_while_le (g : List α → ℕ) (k : α → ℕ) (go : α → Bool) (B : ℕ) (h0 : g [] ≤ B)
    (hg : ∀ c l, g (c :: l) ≤ k c + if go c then g l else 0)
    (hB : ∑ c, (k c + if go c then B else 0) ≤ Fintype.card α * B) (n : ℕ) :
    ∑ v : List.Vector α n, g v.toList ≤ Fintype.card α ^ n * B := by
  induction n with
  | zero =>
    calc ∑ v : List.Vector α 0, g v.toList ≤ ∑ _v : List.Vector α 0, B :=
          Finset.sum_le_sum fun v _ => by
            rw [List.eq_nil_of_length_eq_zero v.toList_length]; exact h0
      _ = _ := by simp [card_vector]
  | succ n ih =>
    rw [← (consEquiv α n).sum_comp, Fintype.sum_prod_type]
    calc ∑ c, ∑ v : List.Vector α n, g (consEquiv α n (c, v)).toList
        ≤ ∑ c, ∑ v : List.Vector α n, (k c + if go c then g v.toList else 0) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun v _ => hg c v.toList
      _ ≤ ∑ c, Fintype.card α ^ n * (k c + if go c then B else 0) :=
          Finset.sum_le_sum fun c _ => by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vector,
              smul_eq_mul, Nat.mul_add]
            refine Nat.add_le_add_left ?_ _
            split
            · exact ih
            · simp
      _ ≤ Fintype.card α ^ n * (Fintype.card α * B) := by
          rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hB
      _ = _ := by rw [pow_succ, mul_assoc]

/-- A bound on the mean over the lists of each length bounds the mean over all lists. -/
theorem expect_le_of_sum_le [Nonempty α] (m : ℕ) (f : List α → ℕ) (b : ℕ → ℕ)
    (h : ∀ n, ∑ v : List.Vector α n, f v.toList ≤ Fintype.card α ^ n * b n) :
    ∑' l, geomUniform α m l * (f l : ℝ≥0∞) ≤ ∑' n, lengthMass m n * (b n : ℝ≥0∞) := by
  rw [tsum_by_length]
  refine ENNReal.tsum_le_tsum fun n => ?_
  simp only [geomUniform_apply, List.Vector.toList_length]
  rw [← Finset.mul_sum, ← card_pow_mul_mass α m n, mul_comm (_ ^ n) (mass α m n), mul_assoc]
  gcongr
  exact_mod_cast h n

end

end Lists

/-! ## Whole numbers -/

namespace Nats

/-- Whole numbers with mean `m`: n has probability `(1/(m+1)) · (m/(m+1))^n`. -/
noncomputable def geom (m : ℕ) : PMF ℕ :=
  ⟨fun n => Lists.lengthMass m n, by
    have := ENNReal.summable.hasSum (f := fun n => Lists.lengthMass m n)
    rwa [Lists.tsum_lengthMass] at this⟩

@[simp] theorem geom_apply (m n : ℕ) : geom m n = Lists.lengthMass m n := rfl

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

end Sized

end BetterBound
