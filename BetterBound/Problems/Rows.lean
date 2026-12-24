import BetterBound.Exec
import BetterBound.Problems.Inputs

/-!
# Rows that hold several things, one after another

Facts for proofs about problems whose input row holds a list of numbers, or a
grid, in pieces of equal length. This file uses only Lean's core library.
-/

namespace BetterBound.Problems

open BetterBound BetterBound.Exec

/-- A list of numbers as one row: each number in exactly `w` binary digits, the
lowest first. -/
def numbersRow (w : Nat) (xs : List Nat) : List Bool := xs.flatMap (digits w)

section Pieces

variable {α β : Type} {f : α → List β} {w : Nat}

theorem length_pieces (hf : ∀ a, (f a).length = w) (xs : List α) :
    (xs.flatMap f).length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [hf, ih, Nat.succ_mul, Nat.add_comm]

/-- Cell `k` of piece `i` of a row of pieces of length `w`. -/
theorem getElem?_pieces (hf : ∀ a, (f a).length = w) (xs : List α) (i k : Nat) (hk : k < w) :
    (xs.flatMap f)[i * w + k]? = xs[i]?.bind fun a => (f a)[k]? := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    match i with
    | 0 =>
      rw [List.flatMap_cons, List.getElem?_append_left (by rw [hf]; omega)]
      simp
    | i + 1 =>
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.succ_mul]; omega), hf,
        show (i + 1) * w + k - w = i * w + k by rw [Nat.succ_mul]; omega, ih]
      simp

end Pieces

theorem length_numbersRow (w : Nat) (xs : List Nat) :
    (numbersRow w xs).length = xs.length * w := length_pieces (length_digits w) xs

/-- Digit `k` of number `i` of the list. -/
theorem bit_numbersRow {w : Nat} {xs : List Nat} {i k : Nat} (hk : k < w) (hi : i < xs.length) :
    bit (numbersRow w xs) (i * w + k) = bit (digits w xs[i]) k := by
  simp only [bit, List.getD_eq_getElem?_getD, numbersRow]
  rw [getElem?_pieces (length_digits w) xs i k hk, List.getElem?_eq_getElem hi]
  rfl

theorem index_lt {i k v n : Nat} (hi : i < n) (hk : k < v) : i * v + k < n * v := by
  have := Nat.mul_le_mul_right v (show i + 1 ≤ n from hi)
  rw [Nat.succ_mul] at this
  omega

/-- The number that the digits of `n` spell, when `n` has at most `w` digits. -/
theorem ofBits_digits : ∀ (w n : Nat), n < 2 ^ w → ofBits (digits w n) = n
  | 0, n, h => by simp at h; subst h; rfl
  | w + 1, n, h => by
    rw [digits, ofBits, ofBits_digits w (n / 2) (by rw [Nat.pow_succ] at h; omega)]
    by_cases h1 : n % 2 = 1 <;> simp [h1] <;> omega

/-- Numbers with the same digits are the same. -/
theorem digits_inj {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : ∀ k, k < w → bit (digits w a) k = bit (digits w b) k) : a = b := by
  have : digits w a = digits w b := by
    apply List.ext_getElem (by simp [length_digits])
    intro k h1 h2
    rw [length_digits] at h1
    have := h k h1
    simp only [bit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem,
      length_digits, h1, Option.getD_some] at this
    revert this
    cases (digits w a)[k] <;> cases (digits w b)[k] <;> simp
  rw [← ofBits_digits w a ha, ← ofBits_digits w b hb, this]

/-! ## Reading a number from a row

Programs copy a number's digits into a small vector and turn that into a number
with `vector->number`. -/

/-- The `w` cells of `x` from `p` on are the digits of `n`. -/
structure At (x : List Bool) (p w n : Nat) : Prop where
  inside : p + w ≤ x.length
  same : ∀ k, k < w → bit x (p + k) = bit (digits w n) k

/-- The first `k` cells of `s` are the first `k` of the `w` digits of `n`. -/
structure Loaded (w n k : Nat) (s : List Bool) : Prop where
  len : s.length = w
  same : ∀ j, j < k → bit s j = bit (digits w n) j

theorem Loaded.start {w n : Nat} {s : List Bool} (h : s.length = w) : Loaded w n 0 s :=
  ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Loaded.next {x s : List Bool} {p w n k : Nat} (h : Loaded w n k s) (hx : At x p w n)
    (hk : k < w) : Loaded w n (k + 1) (s.set k (x.getD (p + k) false)) := by
  refine ⟨by simp [h.len], fun j hj => ?_⟩
  rw [bit_set (by rw [h.len]; exact hk)]
  split
  · subst j; rw [← hx.same k hk]; rfl
  · exact h.same j (by omega)

theorem Loaded.done {s : List Bool} {w n : Nat} (h : Loaded w n w s) (hn : n < 2 ^ w) :
    ofBits s = n := by
  have : s = digits w n := by
    apply List.ext_getElem (by rw [h.len, length_digits])
    intro k h1 h2
    rw [h.len] at h1
    have := h.same k h1
    simp only [bit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, h.len,
      length_digits, h1, Option.getD_some] at this
    revert this
    cases s[k] <;> cases (digits w n)[k] <;> simp
  rw [this, ofBits_digits w n hn]

theorem at_numbersRow {w : Nat} {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    At (numbersRow w xs) (i * w) w xs[i] := by
  refine ⟨?_, fun k hk => bit_numbersRow hk hi⟩
  have := Nat.mul_le_mul_right w (show i + 1 ≤ xs.length from hi)
  rw [length_numbersRow]
  rwa [Nat.succ_mul] at this

/-- The number at the front of a row. -/
theorem at_front {w n : Nat} (y : List Bool) : At (digits w n ++ y) 0 w n := by
  refine ⟨by simp [length_digits], fun k hk => ?_⟩
  simp only [bit, List.getD_eq_getElem?_getD, Nat.zero_add]
  rw [List.getElem?_append_left (by rw [length_digits]; exact hk)]

/-- A number further on in a row. -/
theorem At.after {y : List Bool} {p w n : Nat} (h : At y p w n) {z : List Bool} {l : Nat}
    (hl : z.length = l) : At (z ++ y) (l + p) w n := by
  subst hl
  refine ⟨by have := h.inside; simp; omega, fun k hk => ?_⟩
  rw [← h.same k hk]
  simp only [bit, List.getD_eq_getElem?_getD, Nat.add_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Something holds from `b` on if it holds at `b` or from `b + 1` on. -/
theorem exists_from {p : Nat → Prop} {b : Nat} :
    (∃ e, b ≤ e ∧ p e) ↔ p b ∨ ∃ e, b + 1 ≤ e ∧ p e := by
  constructor
  · rintro ⟨e, h, he⟩
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact .inr ⟨e, h, he⟩
    · exact .inl he
  · rintro (h | ⟨e, h, he⟩)
    · exact ⟨b, Nat.le_refl _, h⟩
    · exact ⟨e, by omega, he⟩

end BetterBound.Problems
