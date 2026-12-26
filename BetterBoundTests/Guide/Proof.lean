import BetterBound.Problems.ContainsOne
import BetterBound.Problems.SortBytesLowMemory

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- Turning cells of `#t` and `#f` into a number works. -/
theorem bools_map (x : List Bool) : bools (x.map .bool) = some x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [bools, ih]

/-- The number is more than 0 exactly if there is a `#t`. -/
theorem ofBits_pos (x : List Bool) : 0 < ofBits x ↔ true ∈ x := by
  induction x with
  | nil => simp [ofBits]
  | cons b x ih => cases b <;> simp [ofBits, ← ih]

/-- The program is right, and it takes at most n + 4 steps on a vector of n cells. -/
theorem spec (x : List Bool) : program.Answers (ContainsOne.args x) fun d n =>
    ContainsOne.Correct x d ∧ n ≤ 4 + x.length := by
  simp only [Program.Answers, ContainsOne.args, putAll, Data.put, putAll_bools]
  enter [bools_map]
  exact ⟨.bool _, rfl, Data.says_bool (by simp [ofBits_pos]), by omega⟩

theorem certificate : Certified ContainsOne.problem program 5 1 :=
  ContainsOne.sizedBy.certify [4, 1] [] 1 0 0 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, by simpa [Lists.polyAt, ContainsOne.size] using h2⟩)
    (by decide +kernel)

end Submission

#print axioms Submission.certificate
#eval ([0, 1, 2, 3] : List Nat).map fun k =>
  (Lists.polyMean 1 (Lists.logP [8, 16] [1, 2] 1 0 k) : Rat) / 2 ^ k
-- [31, 55 / 2, 115 / 4, 247 / 8]

example : Certified SortBytesLowMemory.problem SortBytes.reference 162932420 1 := ⟨SortBytes.reference_certified.valid, SortBytes.reference_certified.size, (by change Program.Without makers SortBytes.reference; decide +kernel), SortBytes.reference_certified.correct, SortBytes.reference_certified.score⟩
