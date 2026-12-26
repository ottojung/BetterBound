import BetterBound.Reader
import BetterBound.Problems.GreatestCommonDivisor.Task

/-!
# The reference program for `greatest-common-divisor`

Euclid's method from about 300 BC, in its first form: take the smaller number away from the
larger one, again and again, until one of them is 0. The other one is the answer. This file
uses only Lean's core library.
-/

namespace BetterBound.Problems.GreatestCommonDivisor

/-- The reference program. -/
def reference : Program := scheme! "
; take the smaller number away from the larger one until one of them is 0
(define (greatest-common-divisor a b)
  (if (= a 0)
      b
      (if (= b 0)
          a
          (if (< a b)
              (greatest-common-divisor a (- b a))
              (greatest-common-divisor (- a b) b)))))"

/-- How many steps the program takes. -/
def cost (a b : Nat) : Nat :=
  if a = 0 then 5 else if b = 0 then 9 else
    18 + a.log2 + b.log2 + if a < b then cost a (b - a) else cost (a - b) b
termination_by a + b

/-- Taking `b` away from `a` changes nothing about which numbers divide both. -/
theorem dvd_sub_iff {a b : Nat} (h : b ≤ a) (d : Nat) : d ∣ a - b ∧ d ∣ b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun ⟨h1, h2⟩ => ⟨by have := Nat.dvd_add h1 h2; rwa [Nat.sub_add_cancel h] at this, h2⟩,
    fun ⟨h1, h2⟩ => ⟨Nat.dvd_sub h1 h2, h2⟩⟩

theorem run (m : Nat) : ∀ a b t, a + b ≤ m →
    Calls reference 0 [.int a, .int b] ⟨[], t⟩ fun v s =>
      (∃ g : Nat, v = .int g ∧ ∀ d, d ∣ g ↔ d ∣ a ∧ d ∣ b) ∧ s.steps = t + cost a b := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a b t hm
    rw [cost]
    enter
    split
    · next h => subst h; exact ⟨⟨b, rfl, by simp⟩, rfl⟩
    · next h =>
      split
      · next h' => subst h'; exact ⟨⟨a, rfl, by simp⟩, rfl⟩
      · next h' =>
        split
        · next hlt =>
          have h1 : shorter a b = a.log2 := by simp [shorter, Nat.min_eq_left (Nat.le_of_lt hlt)]
          have h2 : longest b a (b - a) = b.log2 := by
            unfold longest; congr 1; omega
          rw [show (b : Int) - a = (b - a : Nat) by omega] at h2 ⊢
          refine (ih (m - a) (by omega) a (b - a) _ (by omega)).mono
            fun v s ⟨⟨g, h3, h4⟩, h5⟩ => ⟨⟨g, h3, fun d => ?_⟩, by omega⟩
          rw [h4, and_comm, dvd_sub_iff (by omega), and_comm]
        · next hlt =>
          have h1 : shorter a b = b.log2 := by simp [shorter, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
          have h2 : longest a b (a - b) = a.log2 := by
            unfold longest; congr 1; omega
          rw [show (a : Int) - b = (a - b : Nat) by omega] at h2 ⊢
          refine (ih (m - b) (by omega) (a - b) b _ (by omega)).mono
            fun v s ⟨⟨g, h3, h4⟩, h5⟩ => ⟨⟨g, h3, fun d => ?_⟩, by omega⟩
          rw [h4, dvd_sub_iff (by omega)]

/-- The program is right, and this is how many steps it takes. -/
theorem spec (a b : Nat) : reference.Answers (args a b) fun d n =>
    Correct a b d ∧ n = cost a b := by
  simp only [Program.Answers, args, putAll, Data.put]
  refine (run (a + b) a b 0 (Nat.le_refl _)).mono ?_
  rintro _ s ⟨⟨g, rfl, h1⟩, h2⟩
  have h3 := (h1 g).mp (Nat.dvd_refl g)
  exact ⟨.int g, rfl, ⟨g, rfl, h3.1, h3.2, fun d h4 h5 => (h1 d).mpr ⟨h4, h5⟩⟩, by omega⟩

end BetterBound.Problems.GreatestCommonDivisor
