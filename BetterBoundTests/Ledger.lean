import BetterBound.Ledger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ledger conformance cases

The ledger cases of `docs/SCORING_CONFORMANCE.md`, checked against
`BetterBound.Ledger`. Case numbers refer to that page.
-/

namespace BetterBoundTests.Ledger

open BetterBound Ledger

/-- The start of the ledger cases: the first accepted submission proves 10, so B₀ = 10. -/
def l0 : Ledger := start 10

/-- Case 25: the submission that sets the starting record earns nothing, whatever it proves. -/
theorem first_earns_nothing (a : String) (S : Rat) :
    (start S).award S = 0 ∧ (start S).submit a S = start S := by
  simp [award, submit, start]

/-- Case 8: Alice certifies S = 8, earns 2, and the record becomes 8. -/
def l1 : Ledger := l0.submit "alice" 8
example : l0.award 8 = 2 := by decide +kernel
example : l1.record = 8 ∧ l1.balance "alice" = 2 := by decide +kernel

/-- Case 9: Carol proves S = 15/2 for Alice's program and earns 1/2; Alice earns
nothing from it. -/
def l2 : Ledger := l1.submit "carol" (15 / 2)
example : l2.record = 15 / 2 ∧ l2.balance "carol" = 1 / 2 ∧ l2.balance "alice" = 2 := by
  decide +kernel

/-- Case 10: a bound equal to the record earns nothing and changes nothing. -/
example : l2.submit "bob" (15 / 2) = l2 ∧ l2.award (15 / 2) = 0 := by decide +kernel

/-- Case 11: splitting does not pay. Lowering 15/2 to 7 and then 6 pays 3/2, the
same as going to 6 at once. -/
example : ((l2.submit "dave" 7).submit "dave" 6).balance "dave" = 3 / 2 ∧
    (l2.submit "dave" 6).balance "dave" = 3 / 2 := by decide +kernel

/-- Case 19: early gains dominate. From B₀ = 1000, a first improvement to 400 earns
600; the case 12 theorem below bounds everything later by 400. -/
example : ((start 1000).submit "alice" 400).balance "alice" = 600 := by decide +kernel

/-! ## Case 12: the supply is finite

Points issued plus the current record never change, so after any sequence of
submissions the points issued are exactly B₀ minus the final record. -/

theorem sum_credit (bs : List (String × Rat)) (a : String) (d : Rat) :
    ((credit bs a d).map (·.2)).sum = (bs.map (·.2)).sum + d := by
  induction bs with
  | nil => simp [credit]
  | cons b rest ih =>
    obtain ⟨b, x⟩ := b
    unfold credit
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; ring
    · simp only [List.map_cons, List.sum_cons, ih]; ring

theorem issued_add_record_submit (l : Ledger) (a : String) (S : Rat) :
    (l.submit a S).issued + (l.submit a S).record = l.issued + l.record := by
  unfold submit
  split_ifs
  · simp only [issued, sum_credit]; ring
  · rfl

theorem issued_add_record (l : Ledger) (xs : List (String × Rat)) :
    (l.submitAll xs).issued + (l.submitAll xs).record = l.issued + l.record := by
  induction xs generalizing l with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨a, S⟩ := x
    simp only [submitAll]
    rw [ih, issued_add_record_submit]

theorem issued_start (b0 : Rat) : (start b0).issued = 0 := rfl
theorem record_start (b0 : Rat) : (start b0).record = b0 := rfl

/-- Case 12: after any submissions from a fresh ledger, the points issued are
`B₀ - B`. -/
theorem issued_eq (b0 : Rat) (xs : List (String × Rat)) :
    ((start b0).submitAll xs).issued = b0 - ((start b0).submitAll xs).record := by
  have := issued_add_record (start b0) xs
  rw [issued_start, zero_add, record_start] at this
  linarith

/-- The record never goes up. -/
theorem record_submit_le (l : Ledger) (a : String) (S : Rat) :
    (l.submit a S).record ≤ l.record := by
  unfold submit
  split_ifs with h
  · exact le_of_lt h
  · exact le_rfl

end BetterBoundTests.Ledger
