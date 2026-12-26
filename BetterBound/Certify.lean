import BetterBound.EveryInput
import BetterBound.Problem

/-!
# From a bound on the steps to a certificate

Most problems give an input a size n, and draw the size first: n has the probability
`Lists.lengthMass m n`, with mean m. `SizedBy P size m` says so. Then `SizedBy.certify`
takes a bound on the steps that is a polynomial in n plus another one times a logarithm.
`Listing.Covers.certify` is for problems whose every input can be run.
-/

open scoped ENNReal

namespace BetterBound

/-- The size of an input of `P` is n with probability `Lists.lengthMass m n`: the
mean of any function of the size is the mean over n. -/
def SizedBy (P : Problem) (size : P.Input → ℕ) (m : ℕ) : Prop :=
  ∀ f : ℕ → ℝ≥0∞, ∑' x, P.dist x * f (size x) = ∑' n, Lists.lengthMass m n * f n

section

variable {P : Problem} {size : P.Input → ℕ} {m : ℕ} (hs : SizedBy P size m)
include hs

/-- If `d` times the steps are at most `bound n` on inputs of size n, and the mean
of `bound` is at most `total`, the score is at most `total / d`. -/
theorem SizedBy.certify_mean {p : Program} (d : ℕ) (hd : 0 < d) (bound : ℕ → ℕ) {total : ℕ}
    (hvalid : p.valid = true) (hsize : p.size ≤ P.maxSize) (hbeh : P.Behaves p)
    (h : ∀ x, p.Answers (P.args x) fun a n => P.Correct x a ∧ d * n ≤ bound (size x))
    (ht : ∑' n, Lists.lengthMass m n * (bound n : ℝ≥0∞) ≤ total) : Certified P p total d := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hdt : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  refine P.certify p (fun x => (bound (size x) : ℝ≥0∞) / d) total d hvalid hsize hbeh
    (fun x => (h x).mono fun a n ⟨h1, h2⟩ => ⟨h1, ?_⟩) ?_
  · rw [ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt), mul_comm]
    exact_mod_cast h2
  · simp only [div_eq_mul_inv, ← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    gcongr
    rw [hs fun n => (bound n : ℝ≥0∞)]
    exact ht

/-- On inputs of size n the steps are at most `cs + ds * log2 (a n + b)`, where `cs` and `ds`
are the coefficients of two polynomials in n, lowest first. Then the score is at most
`num / den`, if the last condition says so, which `by decide +kernel` checks. `k` is free:
2^k should be near the usual `a n + b`. Without a logarithm, `ds` is `[]` and `k` is 0. -/
theorem SizedBy.certify {p : Program} (cs ds : List ℕ) (a b k : ℕ) {num den : ℕ}
    (hvalid : p.valid = true) (hsize : p.size ≤ P.maxSize) (hbeh : P.Behaves p)
    (h : ∀ x, p.Answers (P.args x) fun d n => P.Correct x d ∧
      n ≤ Lists.polyAt cs (size x) + Lists.polyAt ds (size x) * (a * size x + b).log2)
    (hb : 0 < den ∧ Lists.polyMean m (Lists.logP cs ds a b k) * den ≤ num * 2 ^ k) :
    Certified P p num den :=
  (hs.certify_mean (2 ^ k) (Nat.two_pow_pos k) (Lists.polyAt (Lists.logP cs ds a b k)) hvalid hsize
    hbeh (fun x => (h x).mono fun _ _ ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left _ h2) (Lists.le_logP cs ds a b k _)⟩)
    (Lists.expect_polyAt_le m _)).weaken num den (Nat.two_pow_pos k) hb.1 hb.2

/-- The same for a bound on `q` times the steps. -/
theorem SizedBy.certify_times {p : Program} (q : ℕ) (cs ds : List ℕ) (a b k : ℕ) {num den : ℕ}
    (hvalid : p.valid = true) (hsize : p.size ≤ P.maxSize) (hbeh : P.Behaves p)
    (h : ∀ x, p.Answers (P.args x) fun d n => P.Correct x d ∧
      q * n ≤ Lists.polyAt cs (size x) + Lists.polyAt ds (size x) * (a * size x + b).log2)
    (hb : 0 < q ∧ 0 < den ∧ Lists.polyMean m (Lists.logP cs ds a b k) * den ≤ num * (2 ^ k * q)) :
    Certified P p num den :=
  (hs.certify_mean (2 ^ k * q) (Nat.mul_pos (Nat.two_pow_pos k) hb.1)
    (Lists.polyAt (Lists.logP cs ds a b k)) hvalid hsize hbeh
    (fun x => (h x).mono fun _ _ ⟨h1, h2⟩ => ⟨h1, by
      rw [Nat.mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ h2) (Lists.le_logP cs ds a b k _)⟩)
    (Lists.expect_polyAt_le m _)).weaken num den
    (Nat.mul_pos (Nat.two_pow_pos k) hb.1) hb.2.1 hb.2.2

/-- The same for `q` times the steps, with one more polynomial `es` that is multiplied by the
square of the logarithm. -/
theorem SizedBy.certify_sq {p : Program} (q : ℕ) (cs ds es : List ℕ) (a b k : ℕ) {num den : ℕ}
    (hvalid : p.valid = true) (hsize : p.size ≤ P.maxSize) (hbeh : P.Behaves p)
    (h : ∀ x, p.Answers (P.args x) fun d n => P.Correct x d ∧
      q * n ≤ Lists.polyAt cs (size x) + Lists.polyAt ds (size x) * (a * size x + b).log2 +
        Lists.polyAt es (size x) * (a * size x + b).log2 ^ 2)
    (hb : 0 < q ∧ 0 < den ∧ Lists.polyMean m (Lists.logP (Lists.scaleP (2 ^ k) cs)
      (Lists.logP ds es a b k) a b k) * den ≤ num * (2 ^ k * 2 ^ k * q)) :
    Certified P p num den := by
  have hq : 0 < 2 ^ k * 2 ^ k * q := by have := hb.1; positivity
  refine (hs.certify_mean _ hq (Lists.polyAt (Lists.logP (Lists.scaleP (2 ^ k) cs)
    (Lists.logP ds es a b k) a b k)) hvalid hsize hbeh (fun x => (h x).mono fun _ n ⟨h1, h2⟩ =>
      ⟨h1, ?_⟩) (Lists.expect_polyAt_le m _)).weaken num den hq hb.2.1 hb.2.2
  refine le_trans ?_ (Lists.le_logP _ _ a b k _)
  have h3 := Lists.le_logP ds es a b k (size x)
  rw [Lists.polyAt_scaleP]
  generalize (a * size x + b).log2 = l at h2 h3 ⊢
  calc 2 ^ k * 2 ^ k * q * n = 2 ^ k * 2 ^ k * (q * n) := by ring
    _ ≤ 2 ^ k * 2 ^ k * (Lists.polyAt cs (size x) + Lists.polyAt ds (size x) * l +
        Lists.polyAt es (size x) * l ^ 2) := by gcongr
    _ = 2 ^ k * (2 ^ k * Lists.polyAt cs (size x) +
        2 ^ k * (Lists.polyAt ds (size x) + Lists.polyAt es (size x) * l) * l) := by ring
    _ ≤ _ := by gcongr

/-- The same with several powers of the logarithm: `d` times the steps are at most
`css` at `log2 (a n + b)`, where `css` has a polynomial in n for each power, lowest first. -/
theorem SizedBy.certify_logs {p : Program} (d : ℕ) (css : List (List ℕ)) (a b k : ℕ) {num den : ℕ}
    (hvalid : p.valid = true) (hsize : p.size ≤ P.maxSize) (hbeh : P.Behaves p)
    (h : ∀ x, p.Answers (P.args x) fun e n => P.Correct x e ∧
      d * n ≤ Lists.logsAt css (size x) (a * size x + b).log2)
    (hb : 0 < d ∧ 0 < den ∧
      Lists.polyMean m (Lists.logsP a b k css) * den ≤ num * (2 ^ (k * css.length) * d)) :
    Certified P p num den :=
  have h2 := Nat.two_pow_pos (k * css.length)
  (hs.certify_mean (2 ^ (k * css.length) * d) (Nat.mul_pos h2 hb.1)
    (Lists.polyAt (Lists.logsP a b k css)) hvalid hsize hbeh
    (fun x => (h x).mono fun _ _ ⟨h3, h4⟩ => ⟨h3, by
      rw [Nat.mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ h4) (Lists.le_logsP a b k _ css)⟩)
    (Lists.expect_polyAt_le m _)).weaken num den (Nat.mul_pos h2 hb.1) hb.2.1 hb.2.2

end

/-- A list: its size is its length. -/
theorem sizedBy_length {α : Type} [Fintype α] [Nonempty α] (m : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' x, Lists.geomUniform α m x * f x.length = ∑' n, Lists.lengthMass m n * f n :=
  Lists.expect_length α m f

/-- A whole number: the size is the number itself. -/
theorem sizedBy_nat (m : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' x, Nats.geom m x * f x = ∑' n, Lists.lengthMass m n * f n := rfl

/-- Inputs of every size, all of one size equally likely. -/
theorem sizedBy_sized (T : ℕ → Type) [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] (m : ℕ)
    (f : ℕ → ℝ≥0∞) :
    ∑' x, Sized.geomUniform T m x * f x.1 = ∑' n, Lists.lengthMass m n * f n :=
  Sized.tsum_size T m f

/-- Inputs of every size, all of one size equally likely. `g` bounds the steps, and `d` times its
mean over the inputs of size n is at most `cs + ds * log2 n`, where `cs` and `ds` are the
coefficients of two polynomials in n. The score follows as in `SizedBy.certify`. -/
theorem Sized.certify {T : ℕ → Type} [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {args : (Σ n, T n) → List Data} {Correct : (Σ n, T n) → Data → Prop} {m maxSize : ℕ}
    {Behaves : Program → Prop} {p : Program} (g : (Σ n, T n) → ℕ) (d : ℕ) (cs ds : List ℕ) (k : ℕ)
    {num den : ℕ} (hvalid : p.valid = true) (hsize : p.size ≤ maxSize) (hbeh : Behaves p)
    (h : ∀ x, p.Answers (args x) fun a n => Correct x a ∧ n ≤ g x)
    (hg : ∀ n, d * ∑ y, g ⟨n, y⟩ ≤
      Fintype.card (T n) * (Lists.polyAt cs n + Lists.polyAt ds n * n.log2))
    (hb : 0 < d ∧ 0 < den ∧
      Lists.polyMean m (Lists.logP cs ds 1 0 k) * den ≤ num * (2 ^ k * d)) :
    Certified ⟨_, args, Correct, geomUniform T m, maxSize, Behaves⟩ p num den := by
  set P : Problem := ⟨_, args, Correct, geomUniform T m, maxSize, Behaves⟩
  have hd : 0 < 2 ^ k * d := by have := hb.1; positivity
  have hd0 : ((2 ^ k * d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hdt : ((2 ^ k * d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine Certified.weaken (a := Lists.polyMean m (Lists.logP cs ds 1 0 k)) (b := 2 ^ k * d)
    (P.certify p (fun x => (g x : ℝ≥0∞)) _ _ hvalid hsize hbeh
      (fun x => (h x).mono fun _ _ ⟨h1, h2⟩ => ⟨h1, by exact_mod_cast h2⟩) ?_)
    num den hd hb.2.1 hb.2.2
  rw [ENNReal.le_div_iff_mul_le (.inl hd0) (.inl hdt), ← ENNReal.tsum_mul_right]
  refine le_trans ?_ (Lists.expect_polyAt_le m _)
  show ∑' x : (Σ n, T n), mass T m x.1 * (g x : ℝ≥0∞) * ((2 ^ k * d : ℕ) : ℝ≥0∞) ≤ _
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun n => ?_
  have h1 := Lists.le_logP cs ds 1 0 k n
  rw [one_mul, add_zero] at h1
  have h2 : (∑ y, g ⟨n, y⟩) * (2 ^ k * d) ≤
      Fintype.card (T n) * Lists.polyAt (Lists.logP cs ds 1 0 k) n :=
    calc _ = 2 ^ k * (d * ∑ y, g ⟨n, y⟩) := by ring
      _ ≤ 2 ^ k * (Fintype.card (T n) * (Lists.polyAt cs n + Lists.polyAt ds n * n.log2)) :=
        Nat.mul_le_mul_left _ (hg n)
      _ = Fintype.card (T n) * (2 ^ k * (Lists.polyAt cs n + Lists.polyAt ds n * n.log2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  rw [tsum_fintype]
  simp only [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← card_mul_mass T m n, mul_comm (Fintype.card (T n) : ℝ≥0∞),
    mul_assoc]
  exact mul_le_mul' le_rfl (by exact_mod_cast h2)

/-! ## Few inputs, all equally likely -/

/-- `l` lists every input of `P` once, each with an answer that is right, and all inputs are
equally likely. -/
structure Listing.Covers (l : Listing) (P : Problem) : Prop where
  inputs : ∃ e : P.Input ≃ Fin l.count, ∀ x, P.dist x = (l.count : ℝ≥0∞)⁻¹ ∧
    P.args x = l.args (e x) ∧ P.Correct x (l.answer (e x))
  behaves : ∀ p, P.Behaves p

/-- Running a program on every input certifies it. -/
theorem Listing.Covers.certify {l : Listing} {P : Problem} (hl : l.Covers P) {p : Program}
    {num den : ℕ} (h : (p.valid && decide (p.size ≤ P.maxSize) && l.passes p num den) = true) :
    Certified P p num den := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hvalid, hsize⟩, h⟩ := h
  obtain ⟨hden, cost, hsum, hrun⟩ := passes_spec h
  obtain ⟨e, he⟩ := hl.inputs
  refine P.certify p (fun x => (cost (e x) : ℝ≥0∞)) num den hvalid hsize (hl.behaves _)
    (fun x => ?_) ?_
  · rw [(he x).2.1]
    refine (hrun (e x) (e x).isLt).mono fun d n ⟨h1, h2⟩ => ⟨h1 ▸ (he x).2.2, by rw [h2]⟩
  · have hN : (∑' x, P.dist x * (cost (e x) : ℝ≥0∞))
        = (((List.range l.count).map cost).sum : ℝ≥0∞) / l.count := by
      simp only [fun x => (he x).1]
      rw [ENNReal.tsum_mul_left, ENNReal.div_eq_inv_mul,
        e.tsum_eq (fun i : Fin l.count => (cost i : ℝ≥0∞)), tsum_fintype,
        Fin.sum_univ_eq_sum_range (fun i => (cost i : ℝ≥0∞)) l.count, ← Nat.cast_sum]
      have hs : ∑ i ∈ Finset.range l.count, cost i = ((List.range l.count).map cost).sum := by
        rw [Finset.sum_range, ← List.sum_ofFn]
        congr 1
        apply List.ext_getElem <;> simp
      rw [hs]
    rw [hN]
    rcases Nat.eq_zero_or_pos l.count with h0 | h0
    · simp [h0]
    · rw [ENNReal.div_le_iff (by exact_mod_cast h0.ne') (ENNReal.natCast_ne_top _),
        ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
        ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hden.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
      exact_mod_cast hsum

end BetterBound
