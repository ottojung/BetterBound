import BetterBound.Certify
import BetterBound.Problems.ContainsOne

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

/-- How likely an input is depends on its length alone, which is 1 on average. -/
theorem sizedBy : SizedBy ContainsOne.problem (List.length (α := Bool)) 1 := sizedBy_length 1

theorem certificate : Certified ContainsOne.problem program 5 1 :=
  sizedBy.certify [4, 1] [] 1 0 0 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, by simpa [Lists.polyAt] using h2⟩)
    (by decide +kernel)

end Submission
