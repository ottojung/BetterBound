import BetterBound.Problems.Entry
import BetterBound.Expectations
import BetterBound.Problems.ErdosStraus.Reference

/-!
# Problem `erdos-straus`: write 4/n as a sum of three fractions 1/a + 1/b + 1/c

* **Input:** a whole number n of at least 1, in register 0. Every other
  register holds 0, and there are no vectors. Input `x` stands for n = x + 1.
* **Correct answer:** register 0 refers to a row of bits: some number w of 1s,
  a 0, then whole numbers a, b and c of at least 1 with 4/n = 1/a + 1/b + 1/c,
  each written with exactly w binary digits, least significant first. If there
  are no such numbers (as for n = 1), the empty row.
* **Distribution:** numbers have mean about 1,000: x has probability
  (1/1001) · (1000/1001)^x.
* **Size cap:** 1,024 bytes, so a table of the hard cases cannot stand in for the search.
* **Reference program:** tries every a up to n and every b up to 2n², and tests
  whether a whole c completes the sum, all by counting; then it finds c by
  counting and writes the row (`ErdosStraus/Search.lean`,
  `ErdosStraus/Reference.lean`). It takes at most a polynomial of degree 7 in n
  steps. A cost of at most n^d has mean at most d! · 1001^d, so its score is at
  most 203,061,801,215,100,695,243,736,460, which is the starting record B₀.

The Erdős–Straus conjecture says that there are such numbers for every n of at
least 2. Known identities give them at once for most n, and proving that an
identity works is the way to a fast program.
-/

open scoped ENNReal

namespace BetterBound.Problems.ErdosStraus

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 1000
  sizeCap := 1024

/-- If every run halts correctly within the polynomial `cs` of n = x + 1
(lowest coefficient first), the program is correct and its score is at most
`Lists.polyMean 1000 cs`. -/
theorem certify_of_poly (p : Scheme.Program) (cs : List ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 1024)
    (h : ∀ x, ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ Lists.polyAt cs (x + 1) ∧ Correct x (run p.code f (init x))) :
    Certified problem p (Lists.polyMean 1000 cs) 1 := by
  refine certify_of_bound problem p (fun (x : ℕ) => (Lists.polyAt cs (x + 1) : ℝ≥0∞)) _ 1
    hvalid hsize trivial (fun x => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h x
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    exact Nats.expect_poly_succ_le 1000 _ cs (fun _ => le_rfl)

/-- The reference program's certificate. -/
theorem reference_certified : Certified problem reference 203061801215100695243736460 1 :=
  certify_of_poly reference [100, 10, 5, 38, 128, 28, 64, 40] reference_valid reference_size
    fun x => by
      obtain ⟨f, hh, hs, hc⟩ := reference_spec x
      refine ⟨f, hh, le_trans hs (le_of_eq ?_), hc⟩
      simp [Lists.polyAt, List.range_succ]
      ring

/-- What the site says about the problem. -/
def entry : Entry where
  id := "erdos-straus"
  title := "Write 4/n as 1/a + 1/b + 1/c"
  summary := "The program takes a whole number n of at least 1 and returns whole \
    numbers a, b and c of at least 1 with 4/n = 1/a + 1/b + 1/c, as a \
    vector: some number w of 1s, a 0, then a, b and c, each with exactly w \
    binary digits, least significant first. If there are none, as for n = 1, \
    it returns an empty vector. Numbers have mean about 1,000: n - 1 has \
    probability (1/1001) * (1000/1001)^(n - 1)."
  budget := 2000000
  sample := .num 5
  oneAnswer := false
  forbids := []

end BetterBound.Problems.ErdosStraus
