import BetterBound.Machine

/-!
# Facts about lists of bytes

A byte is a list of 8 bits, least significant first, and its value is `ofBits`.
A list of bytes is stored in a vector as the bytes one after another
(`List.flatten`). These are the list facts the sorting problem's reference
program needs. They use only Lean's core library.
-/

namespace BetterBound.Problems.SortBytes

open BetterBound

/-- Every byte in the list has 8 bits. -/
def Bytes (l : List (List Bool)) : Prop := ∀ b ∈ l, b.length = 8

/-- Bytes in order of their values. -/
def Sorted (l : List (List Bool)) : Prop := l.Pairwise (fun a b => ofBits a ≤ ofBits b)

theorem Bytes.append {l₁ l₂ : List (List Bool)} (h₁ : Bytes l₁) (h₂ : Bytes l₂) :
    Bytes (l₁ ++ l₂) := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact h₁ b h
  · exact h₂ b h

theorem Bytes.cons {b : List Bool} {l : List (List Bool)} (hb : b.length = 8) (h : Bytes l) :
    Bytes (b :: l) := by
  intro c hc
  rcases List.mem_cons.mp hc with h' | h'
  · exact h' ▸ hb
  · exact h c h'

theorem Bytes.of_perm {l₁ l₂ : List (List Bool)} (hp : l₁.Perm l₂) (h : Bytes l₂) :
    Bytes l₁ := fun b hb => h b (hp.mem_iff.mp hb)

theorem length_flatten_bytes {l : List (List Bool)} (h : Bytes l) :
    l.flatten.length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h b (by simp), ih (fun c hc => h c (by simp [hc]))]
    omega

/-- Reading bit `t` of the byte that follows the bytes `P`. -/
theorem getElem?_flatten_mid {P R : List (List Bool)} {X : List Bool} (hP : Bytes P) (t : Nat)
    (ht : t < X.length) : (P ++ X :: R).flatten[8 * P.length + t]? = X[t]? := by
  simp only [List.flatten_append, List.flatten_cons]
  rw [List.getElem?_append_right (by rw [length_flatten_bytes hP]; omega),
    length_flatten_bytes hP, show 8 * P.length + t - 8 * P.length = t by omega,
    List.getElem?_append_left ht]

/-- Writing bit `t` of the byte that follows the bytes `P`. -/
theorem set_flatten_mid {P R : List (List Bool)} {X : List Bool} (hP : Bytes P) (t : Nat)
    (c : Bool) (ht : t < X.length) :
    (P ++ X :: R).flatten.set (8 * P.length + t) c = (P ++ X.set t c :: R).flatten := by
  simp only [List.flatten_append, List.flatten_cons]
  rw [List.set_append_right _ _ (by rw [length_flatten_bytes hP]; omega),
    length_flatten_bytes hP, show 8 * P.length + t - 8 * P.length = t by omega,
    List.set_append_left _ _ ht]

/-- The half-swapped pair of bytes after `t` bits of `X` and `Y` have been
exchanged. -/
def mixed (X Y : List Bool) (t : Nat) : List Bool := Y.take t ++ X.drop t

theorem length_mixed {X Y : List Bool} (hX : X.length = 8) (hY : Y.length = 8) (t : Nat) :
    (mixed X Y t).length = 8 := by
  simp [mixed, hX, hY]; omega

theorem mixed_zero (X Y : List Bool) : mixed X Y 0 = X := by simp [mixed]

theorem mixed_eight {X Y : List Bool} (hX : X.length = 8) (hY : Y.length = 8) :
    mixed X Y 8 = Y := by
  simp [mixed, ← hX, ← hY]
  rw [List.take_of_length_le (by omega)]

theorem getElem?_mixed {X Y : List Bool} (hX : X.length = 8) (hY : Y.length = 8)
    {t : Nat} (ht : t < 8) : (mixed X Y t)[t]? = X[t]? := by
  simp only [mixed]
  rw [List.getElem?_append_right (by simp; omega)]
  simp [hY, show min t 8 = t by omega]

theorem mixed_set {X Y : List Bool} (hX : X.length = 8) (hY : Y.length = 8)
    {t : Nat} (ht : t < 8) (c : Bool) (hc : Y[t]? = some c) :
    (mixed X Y t).set t c = mixed X Y (t + 1) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set]
  simp only [length_mixed hX hY]
  by_cases hi : i = t
  · subst hi
    simp [ht, mixed, List.getElem?_append_left, hY, hc]
    rw [List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_take_of_lt (by omega)]
    exact hc.symm
  · simp only [mixed, Ne.symm hi, ite_false]
    rcases Nat.lt_or_ge i t with h | h
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt h, List.getElem?_take_of_lt (by omega)]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_take, hY, List.getElem?_drop]
      congr 1
      omega

/-! ## Comparing bytes from the top bit down -/

theorem ofBits_lt_of_top {xs ys : List Bool} :
    ∀ b, xs.length = ys.length → b < xs.length → xs.drop (b + 1) = ys.drop (b + 1) →
      xs[b]? = some false → ys[b]? = some true → ofBits xs < ofBits ys := by
  induction xs generalizing ys with
  | nil => intro b _ hb; simp at hb
  | cons x xs ih =>
    cases ys with
    | nil => intro b h; simp at h
    | cons y ys =>
      intro b hl hb hd hx hy
      cases b with
      | zero =>
        simp at hd hx hy
        subst hd hx hy
        simp [ofBits]
      | succ b =>
        simp only [List.drop_succ_cons] at hd
        simp only [List.getElem?_cons_succ] at hx hy
        have := ih b (by simpa using hl) (by simpa using hb) hd hx hy
        simp only [ofBits]
        cases x <;> cases y <;> simp <;> omega

/-- The first differing bit from the top decides which byte is larger. -/
theorem lt_iff_of_top {xs ys : List Bool} {b : Nat} {bx by' : Bool} (hl : xs.length = ys.length)
    (hb : b < xs.length) (hd : xs.drop (b + 1) = ys.drop (b + 1))
    (hx : xs[b]? = some bx) (hy : ys[b]? = some by') (hne : bx ≠ by') :
    ofBits ys < ofBits xs ↔ bx = true := by
  cases bx <;> cases by'
  · exact absurd rfl hne
  · simp only [Bool.false_eq_true, iff_false, Nat.not_lt]
    exact Nat.le_of_lt (ofBits_lt_of_top b hl hb hd hx hy)
  · simp only [iff_true]
    exact ofBits_lt_of_top b hl.symm (hl ▸ hb) hd.symm hy hx
  · exact absurd rfl hne

theorem drop_eq_of_getElem? {xs ys : List Bool} {b : Nat} (hl : xs.length = ys.length)
    (hd : xs.drop (b + 1) = ys.drop (b + 1)) (hb : b < xs.length)
    (he : xs[b]? = ys[b]?) : xs.drop b = ys.drop b := by
  have hb' : b < ys.length := hl ▸ hb
  rw [List.drop_eq_getElem_cons hb, List.drop_eq_getElem_cons hb', hd]
  rw [List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hb'] at he
  simp at he
  rw [he]

/-! ## Inserting a byte into a sorted list -/

theorem sorted_insert_stop {A B : List (List Bool)} {v : List Bool}
    (hAB : Sorted (A ++ B)) (hA : ∀ a ∈ A, ofBits a < ofBits v)
    (hB : ∀ b ∈ B.head?, ofBits v ≤ ofBits b) : Sorted (A ++ v :: B) := by
  unfold Sorted at *
  rw [List.pairwise_append] at hAB ⊢
  obtain ⟨hA', hB', hAB'⟩ := hAB
  refine ⟨hA', ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨?_, hB'⟩
    intro b hb
    cases B with
    | nil => simp at hb
    | cons b₀ B =>
      have h0 : ofBits v ≤ ofBits b₀ := hB b₀ (by simp)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h0
      · rw [List.pairwise_cons] at hB'
        exact Nat.le_trans h0 (hB'.1 b hb)
  · intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.le_of_lt (hA a ha)
    · exact hAB' a ha b hb

end BetterBound.Problems.SortBytes
