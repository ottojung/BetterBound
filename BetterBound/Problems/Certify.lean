import BetterBound.EveryInput
import BetterBound.Expectations

/-!
# From a bound on the steps to a certificate

Most problems of the catalog give an input a size n, and draw the size first: n
has the probability `Lists.lengthMass m n`, with mean m. Then a bound on the
steps in terms of n alone gives a bound on the score. The lemmas here do that
once for all such problems. `SizedBy P size m` says that a problem is of this
kind.
-/

open scoped ENNReal

namespace BetterBound

/-- The same score bound, written as another fraction. -/
theorem Certified.rewrite {P : Problem} {p : Scheme.Program} {a b : ℕ} (h : Certified P p a b)
    (c d : ℕ) (hb : 0 < b) (hd : 0 < d) (e : a * d = c * b) : Certified P p c d := by
  refine { h with score := le_trans h.score (le_of_eq ?_) }
  rw [ENNReal.div_eq_div_iff (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top d)
    (by exact_mod_cast hb.ne') (ENNReal.natCast_ne_top b)]
  rw [mul_comm (d : ℝ≥0∞), mul_comm (b : ℝ≥0∞)]
  exact_mod_cast e

/-- The size of an input of `P` is n with probability `Lists.lengthMass m n`: the
mean of any function of the size is the mean over n. -/
def SizedBy (P : Problem) (size : P.Input → ℕ) (m : ℕ) : Prop :=
  ∀ f : ℕ → ℝ≥0∞, ∑' x, P.dist x * f (size x) = ∑' n, Lists.lengthMass m n * f n

/-- What a proof about program `p` shows: on every input it halts with a correct
answer, and `d` times its steps are at most `bound` of the input's size. -/
def Meets (P : Problem) (size : P.Input → ℕ) (p : Scheme.Program) (d : ℕ) (bound : ℕ → ℕ) : Prop :=
  ∀ x, ∃ f, (run p.code f (P.init x)).status = .halted ∧
    d * (run p.code f (P.init x)).steps ≤ bound (size x) ∧ P.Correct x (run p.code f (P.init x))

/-- From what a proof about the program shows, `d` times the steps being at most
`g x` on input `x`, and a comparison of `g` with the bound. -/
theorem Meets.of {P : Problem} {size : P.Input → ℕ} {p : Scheme.Program} {d : ℕ} {bound : ℕ → ℕ}
    {g : P.Input → ℕ}
    (h : ∀ x, ∃ f, (run p.code f (P.init x)).status = .halted ∧
      d * (run p.code f (P.init x)).steps ≤ g x ∧ P.Correct x (run p.code f (P.init x)))
    (hg : ∀ x, g x ≤ bound (size x)) : Meets P size p d bound := fun x => by
  obtain ⟨f, h1, h2, h3⟩ := h x
  exact ⟨f, h1, le_trans h2 (hg x), h3⟩

/-- The same for a bound on the steps themselves. -/
theorem Meets.one {P : Problem} {size : P.Input → ℕ} {p : Scheme.Program} {bound : ℕ → ℕ}
    {g : P.Input → ℕ}
    (h : ∀ x, ∃ f, (run p.code f (P.init x)).status = .halted ∧
      (run p.code f (P.init x)).steps ≤ g x ∧ P.Correct x (run p.code f (P.init x)))
    (hg : ∀ x, g x ≤ bound (size x)) : Meets P size p 1 bound := fun x => by
  obtain ⟨f, h1, h2, h3⟩ := h x
  exact ⟨f, h1, le_trans (le_of_eq (one_mul _)) (le_trans h2 (hg x)), h3⟩

section

variable {P : Problem} {size : P.Input → ℕ} {m : ℕ} (hs : SizedBy P size m)
include hs

/-- If `d` times the steps are at most `bound n` on inputs of size n, and the mean
of `bound` is at most `total`, the score is at most `total / d`. -/
theorem SizedBy.certify {p : Scheme.Program} {d : ℕ} (hd : 0 < d) {bound : ℕ → ℕ} {total : ℕ}
    (hvalid : p.valid = true) (hsize : p.code.byteSize ≤ P.sizeCap) (hbeh : P.Behaves p.code)
    (h : Meets P size p d bound)
    (ht : ∑' n, Lists.lengthMass m n * (bound n : ℝ≥0∞) ≤ total) : Certified P p total d := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hdt : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  refine certify_of_bound P p (fun x => (bound (size x) : ℝ≥0∞) / d) total d hvalid hsize hbeh
    (fun x => ?_) ?_
  · obtain ⟨f, hh, hc, hr⟩ := h x
    refine ⟨f, hh, ?_, hr⟩
    rw [ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt), mul_comm]
    exact_mod_cast hc
  · simp only [div_eq_mul_inv, ← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    gcongr
    rw [hs fun n => (bound n : ℝ≥0∞)]
    exact ht

/-- Steps of at most `(a n² + b n + c) / d` have mean at most
`(a m (2 m + 1) + b m + c) / d`. -/
theorem SizedBy.certify_quadratic {p : Scheme.Program} (a b c : ℕ) {d : ℕ} (hd : 0 < d)
    (hvalid : p.valid = true) (hsize : p.code.byteSize ≤ P.sizeCap) (hbeh : P.Behaves p.code)
    (h : Meets P size p d fun n => a * n * n + b * n + c) :
    Certified P p (a * (m * (2 * m + 1)) + b * m + c) d := by
  refine hs.certify hd hvalid hsize hbeh h (le_of_eq ?_)
  rw [← Lists.expect_poly m a b c]
  congr 1; funext n; push_cast; ring

/-- Steps of at most the polynomial `cs` in n, its coefficients listed from the
lowest, have mean at most `Lists.polyMean m cs`. -/
theorem SizedBy.certify_poly {p : Scheme.Program} (cs : List ℕ)
    (hvalid : p.valid = true) (hsize : p.code.byteSize ≤ P.sizeCap) (hbeh : P.Behaves p.code)
    (h : Meets P size p 1 fun n => Lists.polyAt cs n) :
    Certified P p (Lists.polyMean m cs) 1 :=
  hs.certify one_pos hvalid hsize hbeh h (Lists.expect_polyAt_le m cs)

end

/-- Lists of length n: a problem whose input is a list. -/
theorem sizedBy_length {α : Type} [Fintype α] [Nonempty α] (m : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' x, Lists.geomUniform α m x * f x.length = ∑' n, Lists.lengthMass m n * f n :=
  Lists.expect_length α m f

/-- Whole numbers: the size is the number itself. -/
theorem sizedBy_nat (m : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' x, Nats.geom m x * f x = ∑' n, Lists.lengthMass m n * f n := rfl

/-- Inputs of every size, all of one size equally likely. -/
theorem sizedBy_sized (T : ℕ → Type) [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] (m : ℕ)
    (f : ℕ → ℝ≥0∞) :
    ∑' x, Sized.geomUniform T m x * f x.1 = ∑' n, Lists.lengthMass m n * f n :=
  Sized.tsum_size T m f

/-! ## Few inputs, all equally likely -/

/-- `l` lists every input of `P` once, each with an answer that is correct, all
inputs are equally likely, and `P` asks for nothing beyond right answers. -/
structure Listing.Covers (l : Listing) (P : Problem) : Prop where
  inputs : ∃ e : P.Input ≃ Fin l.count, ∀ x, P.dist x = (l.count : ℝ≥0∞)⁻¹ ∧
    P.init x = (l.input (e x)).init ∧ ∀ s, (l.answer (e x)).isAnswer s → P.Correct x s
  behaves : ∀ p, P.Behaves p

/-- Running a program on every input certifies it. `rounds` is how many times in a
row a procedure of the program may call itself. -/
theorem Listing.Covers.certify {l : Listing} {P : Problem} (hl : l.Covers P) (p : Scheme.Program)
    (rounds : ℕ) {num den : ℕ} (h : l.accepts P.sizeCap p rounds num den = true) :
    Certified P p num den := by
  obtain ⟨hvalid, hsize, hden, hpass⟩ := Listing.accepts_spec h
  obtain ⟨cost, hrun, hsum⟩ := Listing.passes_spec hpass
  obtain ⟨e, he⟩ := hl.inputs
  refine certify_of_bound P p (fun x => (cost (e x) : ℝ≥0∞)) num den hvalid hsize (hl.behaves _)
    (fun x => ?_) ?_
  · obtain ⟨f, h1, h2, h3⟩ := hrun (e x) (e x).isLt
    rw [(he x).2.1]
    exact ⟨f, h1, by rw [h2], (he x).2.2 _ h3⟩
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
    change (∑' x, P.dist x * (cost (e x) : ℝ≥0∞)) ≤ _
    rw [hN]
    rcases Nat.eq_zero_or_pos l.count with h0 | h0
    · simp [h0]
    · rw [ENNReal.div_le_iff (by exact_mod_cast h0.ne') (ENNReal.natCast_ne_top _),
        ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
        ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hden.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
      exact_mod_cast hsum

end BetterBound
