import BetterBound.Problems.Entry
import BetterBound.Expectations
import BetterBound.Problems.EditDistance.Reference

/-!
# Problem `edit-distance`: how different are two strands of DNA?

* **Input:** two strands in the letters A, C, G and T (numbers 0 to 3, two bits
  each, the lower bit first): as many 1s as the first strand has letters, a 0,
  the first strand, then the second, in a row that register 0 refers to. Every
  other register holds 0.
* **Correct answer:** register 0 holds the fewest single-letter changes (put in,
  take out or replace a letter) that turn the first strand into the second.
* **Distribution:** the first strand has 100 letters on average: its length is n
  with probability (1/101) · (100/101)^n, and each letter is any of the four
  with equal chance. The second strand is the first with a few changes: each
  letter is kept with probability 13/16, and otherwise, with probability 1/16
  each, replaced by a random letter, taken out, or followed by a random letter
  put in. An input gives each letter of the first strand a roll from 0 to 15 and
  a spare letter, which say what happens there (`second`).
* **Reference program:** fills in the whole table of distances between the
  strands' ends, one row at a time (`EditDistance/Reference.lean`). With N the
  two strands' letters together, it takes at most `5 N³ + 43 N² + 26 N + 36`
  steps. N is at most 3n, so a cost of at most n^d has mean at most d! · 101^d,
  and its score is at most 842,447,298, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.EditDistance

open BetterBound

/-- One letter of the first strand, its roll and its spare letter. -/
abbrev Site := Fin 4 × Fin 16 × Fin 4

/-- The first strand. -/
def first (x : List Site) : List ℕ := x.map fun e => e.1.val

/-- The second strand: at roll 0 the letter is replaced by the spare letter, at
roll 1 it is taken out, at roll 2 the spare letter is put in after it, and
otherwise it is kept. -/
def piece (e : Site) : List ℕ :=
  if e.2.1 = 0 then [e.2.2.val] else if e.2.1 = 1 then [] else if e.2.1 = 2 then
    [e.1.val, e.2.2.val] else [e.1.val]

/-- The second strand. -/
def second (x : List Site) : List ℕ := x.flatMap piece

theorem length_piece_le (e : Site) : (piece e).length ≤ 2 := by
  unfold piece; split_ifs <;> simp

theorem length_first (x : List Site) : (first x).length = x.length := by simp [first]

theorem length_second_le (x : List Site) : (second x).length ≤ 2 * x.length := by
  induction x with
  | nil => simp [second]
  | cons e x ih =>
    have := length_piece_le e
    simp only [second, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem lt_four_first (x : List Site) : ∀ a ∈ first x, a < 4 := by
  intro a h; simp only [first, List.mem_map] at h; obtain ⟨e, -, rfl⟩ := h; exact e.1.isLt

theorem lt_four_second (x : List Site) : ∀ a ∈ second x, a < 4 := by
  intro a h
  simp only [second, piece, List.mem_flatMap] at h
  obtain ⟨e, -, he⟩ := h
  split at he <;> (try split at he) <;> (try split at he) <;> simp at he <;>
    rcases he with rfl | rfl <;> omega

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := List Site
  init x := init (first x) (second x)
  Correct x s := Correct (first x) (second x) s
  dist := Lists.geomUniform Site 100
  sizeCap := 10240

/-- If every run halts correctly within the polynomial `cs` of the first
strand's length (lowest coefficient first), the program is correct and its
score is at most `Lists.polyMean 100 cs`. -/
theorem certify_of_poly (p : Scheme.Program) (cs : List ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x : List Site, ∃ f, (run p.code f (init (first x) (second x))).status = .halted ∧
      (run p.code f (init (first x) (second x))).steps ≤ Lists.polyAt cs x.length ∧
      Correct (first x) (second x) (run p.code f (init (first x) (second x)))) :
    Certified problem p (Lists.polyMean 100 cs) 1 := by
  refine certify_of_bound problem p (fun (x : List Site) => (Lists.polyAt cs x.length : ℝ≥0∞)) _ 1
    hvalid hsize trivial (fun x => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h x
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    exact Lists.expect_poly_le 100 _ cs (fun _ => le_rfl)

/-- The reference program's certificate: its score is at most 842,447,298 = B₀. -/
theorem reference_certified : Certified problem reference 842447298 1 :=
  certify_of_poly reference [36, 78, 387, 135] reference_valid reference_size fun x => by
    obtain ⟨f, hh, hs, hc⟩ := reference_spec (first x) (second x) (lt_four_first x)
      (lt_four_second x)
    refine ⟨f, hh, le_trans hs ?_, hc⟩
    have hN : (first x).length + (second x).length ≤ 3 * x.length := by
      have := length_second_le x; rw [length_first]; omega
    have e : Lists.polyAt [36, 78, 387, 135] x.length =
        36 + 78 * x.length + 387 * x.length ^ 2 + 135 * x.length ^ 3 := by
      simp [Lists.polyAt, List.range_succ]; ring
    rw [e]
    generalize (first x).length + (second x).length = N at hN ⊢
    generalize x.length = n at hN ⊢
    have h3 : N ^ 3 ≤ (3 * n) ^ 3 := Nat.pow_le_pow_left hN 3
    have h2 : N ^ 2 ≤ (3 * n) ^ 2 := Nat.pow_le_pow_left hN 2
    rw [show (3 * n) ^ 3 = 27 * n ^ 3 by ring] at h3
    rw [show (3 * n) ^ 2 = 9 * n ^ 2 by ring] at h2
    simp only [pow_one, pow_zero, mul_one]
    linarith

/-- What the site says about the problem. -/
def entry : Entry where
  id := "edit-distance"
  title := "How different are two strands of DNA?"
  summary := "The program takes two strands in the letters A, C, G and T (numbers 0 to \
    3, two bits each, lower bit first), as a vector of as many 1s as the \
    first strand has letters, a 0, the first strand, then the second. It \
    returns the fewest single-letter changes that turn the first into the \
    second, where a change puts in, takes out or replaces one letter. The \
    first strand has 100 letters on average: its length is n with \
    probability (1/101) * (100/101)^n, and its letters are random. The \
    second is always the first with a few random changes: each letter is kept with \
    probability 13/16, and otherwise, with probability 1/16 each, replaced \
    by a random letter, taken out, or followed by a random letter put in. Two strands \
    that this cannot give, such as AC and TTTTT, never come up."
  budget := 2000000
  sample := .bits "11110001 00111000 111"

theorem oneAnswer : OneAnswer problem := .number fun _ _ h => h

end BetterBound.Problems.EditDistance
