import BetterBound.Problems.Entry
import BetterBound.Distributions
import BetterBound.Problems.SortBytes.Reference

/-!
# Problem `sort-bytes`: sort a list of bytes

* **Input:** a list of bytes. A byte is 8 bits, least significant first, and its
  value is the number they spell. The bytes sit one after another in a vector
  referred to by register 0. Every other register holds 0.
* **Correct answer:** the machine halts with register 0 referring to a vector
  that holds the same bytes, in order of their values from smallest to largest.
* **Distribution:** lists have 1,000 bytes on average. The length is n with
  probability (1/1001) · (1000/1001)^n, so each length is a little less likely
  than the one before it, and all lists of one length are equally likely.
* **Reference program:** bubble sort, written in Scheme (`Reference.lean`). It
  takes at most `155 n² + 14` steps on n bytes. The mean of n is 1,000 and the
  mean of n² is 2,001,000, so its score is at most 155 · 2,001,000 + 14 =
  310,155,014, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.SortBytes

open BetterBound

/-- A byte: 8 bits, least significant first. -/
abbrev Byte := List.Vector Bool 8

instance : Nonempty Byte := ⟨List.Vector.replicate 8 false⟩

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := List Byte
  init x := init (x.map List.Vector.toList)
  Correct x s := Correct (x.map List.Vector.toList) s
  dist := Lists.geomUniform Byte 1000
  sizeCap := 10240

theorem bytes_map (x : List Byte) : Bytes (x.map List.Vector.toList) := by
  intro b hb
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
  exact v.toList_length

/-- If every run on n bytes halts correctly within `a n² + b n + c` steps, the
program is correct and its score is at most `2,001,000 a + 1,000 b + c`, because
n has mean 1,000 and n² has mean 2,001,000. This is the usual way to certify a
program for this problem; a linear bound is the case `a = 0`. -/
theorem certify_of_quadratic (p : Scheme.Program) (a b c : ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x : List (List Bool), Bytes x → ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ a * x.length * x.length + b * x.length + c ∧
      Correct x (run p.code f (init x))) :
    Certified problem p (2001000 * a + 1000 * b + c) 1 where
  valid := hvalid
  size := hsize
  correct := by
    intro x
    obtain ⟨f, hh, -, hc⟩ := h _ (bytes_map x)
    exact ⟨_, final_eq hh, hc⟩
  behaves := trivial
  score := by
    rw [Nat.cast_one, div_one]
    push_cast
    refine le_trans (Problem.score_le_of_time_le problem p.code
      (fun x => (a : ℝ≥0∞) * (x : List Byte).length * x.length + b * x.length + c) ?_) ?_
    · intro x
      change List Byte at x
      obtain ⟨f, hh, hs, -⟩ := h _ (bytes_map x)
      have ht : time p.code (problem.init x) = (run p.code f (init (x.map List.Vector.toList))).steps :=
        time_eq hh
      have hl : (x.map List.Vector.toList).length = x.length := List.length_map _
      rw [hl] at hs
      rw [ht]
      exact_mod_cast hs
    · refine le_trans (Lists.expect_quadratic_le Byte 1000 _ a b c (fun _ => le_rfl)) (le_of_eq ?_)
      push_cast
      ring

/-- The reference program's certificate: its score is at most 310,155,014 = B₀. -/
theorem reference_certified : Certified problem reference 310155014 1 :=
  certify_of_quadratic reference 155 0 14 (by decide +kernel) (by decide +kernel)
    fun x hx => (reference_spec x hx).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-bytes"
  title := "Sort a list of bytes"
  summary := "The program takes a vector holding a list of bytes, one after \
    another, each 8 bits with the least significant bit first. It returns a \
    vector, which may be the input vector itself, holding the same bytes \
    from the smallest value to the largest. Lists have 1,000 bytes on \
    average: the length is n with probability (1/1001) * (1000/1001)^n, and \
    every list of that length is equally likely."
  budget := 2000000
  sample := .bits "00010011 11000000 10110010"

/-- Bytes with the same value are the same. -/
theorem ofBits_inj : ∀ {a b : List Bool}, a.length = b.length → ofBits a = ofBits b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    have : ofBits a = ofBits b := by
      cases x <;> cases y <;> simp only [ofBits] at h <;> simp at h <;> omega
    have hx : x = y := by
      cases x <;> cases y <;> simp only [ofBits] at h <;> simp at h ⊢ <;> omega
    rw [hx, ofBits_inj (Nat.succ.inj hl) this]

/-- There is only one way to put bytes in order. -/
theorem oneAnswer : OneAnswer problem := by
  rintro x s t ⟨i, a, hs, ha, pa, sa⟩ ⟨j, b, ht, hb, pb, sb⟩
  have hx := bytes_map x
  have : a = b := (pa.trans pb.symm).eq_of_pairwise
    (fun u v hu hv h h' => ofBits_inj
      ((hx u (pa.mem_iff.mp hu)).trans (hx v (pb.mem_iff.mp hv)).symm) (Nat.le_antisymm h h')) sa sb
  simp only [returned, hs, ht, ha, hb, this]

end BetterBound.Problems.SortBytes
