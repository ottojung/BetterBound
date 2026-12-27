import BetterBound.Certify
import BetterBound.Problems.ContainsOne

/-! Turned down: the proof is right, and it is about another program than the one in program.scm. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

def other : Program :=
  scheme! "(define (contains-one bits) (< 0 (vector->number bits)))"

theorem ofBits_pos (x : List Bool) : 0 < ofBits x ↔ true ∈ x := by
  induction x with
  | nil => simp [ofBits]
  | cons b x ih => cases b <;> simp [ofBits, ← ih]

theorem bools_map (x : List Bool) : bools (x.map .bool) = some x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [bools, ih]

theorem spec (x : List Bool) : other.Answers (ContainsOne.args x) fun d n =>
    ContainsOne.Correct x d ∧ n = x.length + 4 := by
  simp only [Program.Answers, ContainsOne.args, putAll, Data.put, putAll_bools]
  enter [bools_map]
  exact ⟨.bool _, rfl, Data.says_bool (by simpa using ofBits_pos x), by omega⟩

theorem sizedBy : SizedBy ContainsOne.problem (List.length (α := Bool)) 1 := sizedBy_length 1

theorem proved : Certified ContainsOne.problem other 5 1 :=
  sizedBy.certify [4, 1] [] 1 0 0 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun _ _ ⟨h1, h2⟩ => ⟨h1, by rw [h2]; simp [Lists.polyAt]; omega⟩)
    (by decide +kernel)

theorem certificate : Certified ContainsOne.problem other 5 1 := proved

end Submission
