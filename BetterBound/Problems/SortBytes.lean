import BetterBound.Distributions
import BetterBound.Problems.SortBytes.Reference

/-!
# Problem `sort-bytes-v2`: sort a short list of bytes

The first real problem. Version 2 takes programs in the Scheme language only;
version 1 (`sort-bytes`) also took raw machine instructions and is closed.

* **Input:** a list of bytes. A byte is 8 bits, least significant first, and its
  value is the number they spell. The bytes sit one after another in a vector
  referred to by register 0. Every other register holds 0.
* **Correct answer:** the machine halts with register 0 referring to a vector
  that holds the same bytes, in order of their values from smallest to largest.
* **Distribution:** a list of n bytes has probability 1/(2^(n+1) · 256^n): its
  length is n with probability 1/2^(n+1), and all lists of one length are
  equally likely.
* **Size cap:** 10,240 bytes.
* **Reference program:** insertion sort, written in Scheme
  (`Reference.lean`). It takes at most `174 n² + 121 n + 5` steps on n bytes,
  so its score is at most 3·174 + 121 + 5 = 648, which is the starting record
  B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.SortBytes

open BetterBound

/-- A byte: 8 bits, least significant first. -/
abbrev Byte := List.Vector Bool 8

instance : Nonempty Byte := ⟨List.Vector.replicate 8 false⟩

/-- The problem, version 2: submissions are Scheme programs. -/
noncomputable def problem : Problem where
  Input := List Byte
  init x := init (x.map List.Vector.toList)
  Correct x s := Correct (x.map List.Vector.toList) s
  dist := Lists.geomUniform Byte
  sizeCap := 10240

theorem bytes_map (x : List Byte) : Bytes (x.map List.Vector.toList) := by
  intro b hb
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
  exact v.toList_length

/-- If every run on n bytes halts correctly within `a n² + b n + c` steps, the
program is correct and its score is at most `3a + b + c`. This is the usual way
to certify a program for this problem. -/
theorem certify_of_quadratic (p : Lang.Scheme) (a b c : ℕ)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x : List (List Bool), Bytes x → ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ a * x.length * x.length + b * x.length + c ∧
      Correct x (run p.code f (init x))) :
    Certified problem p (3 * a + b + c) 1 where
  size := hsize
  correct := by
    intro x
    obtain ⟨f, hh, -, hc⟩ := h _ (bytes_map x)
    exact ⟨_, final_eq hh, hc⟩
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
    · exact Lists.expect_quadratic_le Byte _ a b c (fun _ => le_rfl)

/-- The reference program's certificate: its score is at most 648 = B₀. -/
theorem reference_certified : Certified problem reference 648 1 :=
  certify_of_quadratic reference 174 121 5 (by decide) reference_spec

end BetterBound.Problems.SortBytes
