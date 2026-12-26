import BetterBound.Language

/-!
# Numbers and their binary digits

For programs that use `number->vector`. This file uses only Lean's core library.
-/

namespace BetterBound

theorem toBits_eq (n : Nat) :
    toBits n = if n = 0 then [] else decide (n % 2 = 1) :: toBits (n / 2) := by
  have h : ∀ f g n, n ≤ f → n ≤ g → toBits.go f n = toBits.go g n := by
    intro f
    induction f with
    | zero => intro g n h1 _; cases g <;> simp [toBits.go, show n = 0 by omega]
    | succ f ih =>
      intro g n h1 h2
      cases g with
      | zero => simp [toBits.go, show n = 0 by omega]
      | succ g => simp only [toBits.go]; split; rfl; rw [ih g (n / 2) (by omega) (by omega)]
  cases n with
  | zero => rfl
  | succ n => simp only [toBits, toBits.go]; rw [h n ((n + 1) / 2) _ (by omega) (by omega)]

/-- The digits of a number spell the number. -/
theorem ofBits_toBits (n : Nat) : ofBits (toBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [toBits_eq]
    split
    · next h => rw [h]; rfl
    · next h =>
      rw [ofBits, ih _ (by omega)]
      by_cases h2 : n % 2 = 1 <;> simp [h2] <;> omega

/-- A number below 2^w has at most w digits. -/
theorem length_toBits_le {w n : Nat} (h : n < 2 ^ w) : (toBits n).length ≤ w := by
  induction w generalizing n with
  | zero => rw [show n = 0 by simpa using h]; exact Nat.le_refl 0
  | succ w ih =>
    rw [toBits_eq]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih (by rw [Nat.pow_succ] at h; omega))

/-- Digits of which the last is 1 are the digits of the number that they spell. -/
theorem toBits_ofBits (l : List Bool) :
    toBits (ofBits (l ++ [true])) = l ++ [true] ∧ 0 < ofBits (l ++ [true]) := by
  induction l with
  | nil => decide
  | cons b l ih =>
    have h : ofBits (b :: l ++ [true]) = b.toNat + 2 * ofBits (l ++ [true]) := rfl
    have h1 : (b.toNat + 2 * ofBits (l ++ [true])) / 2 = ofBits (l ++ [true]) := by
      cases b <;> simp <;> omega
    have h2 : decide ((b.toNat + 2 * ofBits (l ++ [true])) % 2 = 1) = b := by
      cases b <;> simp <;> omega
    rw [h, toBits_eq, ite_eq_right (by omega), h1, h2, ih.1]
    exact ⟨rfl, by omega⟩

theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    show b.toNat + 2 * ofBits l < 2 ^ (l.length + 1)
    rw [Nat.pow_succ]; cases b <;> simp <;> omega

end BetterBound
