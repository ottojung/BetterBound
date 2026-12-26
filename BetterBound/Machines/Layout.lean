import BetterBound.Machines.Runs
import BetterBound.Machines.Work
/-!
# How the values of a program lie in the memory of a RAM

`#f` is 0, `#t` is 1, and a number `n` is `n + K`, which is at least 2. A vector is an address: its
length lies there, and its cells come after that. New vectors are put behind all others.
-/
namespace BetterBound.Machines

/-- A word for a value. `A` has the address of each vector. -/
def Enc (K : Nat) (A : List Nat) : Val → Nat → Prop
  | .int z, n => (n : Int) = z + K ∧ 2 ≤ n ∧ n < 2 * K
  | .bool b, n => n = b.toNat
  | .vec id, n => A[id]? = some n

/-- The number has a word. -/
def Fits (K : Nat) : Val → Prop
  | .int z => 2 ≤ z + K ∧ z < K
  | _ => True

/-- The memory shows the heap `H`, and is free from `top` on. -/
structure Rep (lo K : Nat) (A : List Nat) (H : Heap) (mem : Nat → Nat) (top : Nat) : Prop where
  size : A.length = H.length
  low : lo ≤ top
  block : ∀ {id a : Nat} {cells : List Val}, A[id]? = some a → H[id]? = some cells →
    lo ≤ a ∧ a + cells.length + 1 ≤ top ∧ mem a = cells.length ∧
    ∀ i v, cells[i]? = some v → Enc K A v (mem (a + 1 + i))
  apart : ∀ {id id' a a' : Nat} {cells cells' : List Val}, id < id' → A[id]? = some a → A[id']? = some a' →
    H[id]? = some cells → H[id']? = some cells' → a + cells.length + 1 ≤ a'

theorem Enc.grow {K A v n} (h : Enc K A v n) {A' : List Nat} (ha : A <+: A') : Enc K A' v n := by
  cases v with
  | int | bool => exact h
  | vec id =>
    obtain ⟨B, rfl⟩ := ha
    simp only [Enc] at h ⊢
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

theorem Rep.new {lo K A H mem mem' top} (h : Rep lo K A H mem top) {cells : List Val}
    (same : ∀ a, a < top → mem' a = mem a) (hl : mem' top = cells.length)
    (hc : ∀ i v, cells[i]? = some v → Enc K A v (mem' (top + 1 + i))) :
    Rep lo K (A ++ [top]) (H ++ [cells]) mem' (top + cells.length + 1) := by
  have hs := h.size
  have look : ∀ {α : Type} {l : List α} {x y : α} {i : Nat}, (l ++ [x])[i]? = some y →
      l[i]? = some y ∧ i < l.length ∨ i = l.length ∧ y = x := by
    intro α l x y i hi
    rw [List.getElem?_append] at hi
    split at hi
    · next h => exact .inl ⟨hi, h⟩
    · next h =>
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hi
      simp only [List.length_cons, List.length_nil] at h1
      exact .inr ⟨by omega, by simpa using h2.symm⟩
  refine ⟨by simp [hs], by have := h.low; omega, ?_, ?_⟩
  · intro id a cs h1 h2
    rcases look h1 with ⟨h1, _⟩ | ⟨h1, rfl⟩ <;> rcases look h2 with ⟨h2, _⟩ | ⟨h3, rfl⟩
    · obtain ⟨b1, b2, b3, b4⟩ := h.block h1 h2
      refine ⟨b1, by omega, by rw [same _ (by omega), b3], fun i v hv => ?_⟩
      have := (List.getElem?_eq_some_iff.mp hv).1
      rw [same _ (by omega)]; exact (b4 i v hv).grow (List.prefix_append _ _)
    · omega
    · omega
    · exact ⟨h.low, Nat.le_refl _, hl, fun i v hv => (hc i v hv).grow (List.prefix_append _ _)⟩
  · intro id id' a a' cs cs' hi h1 h2 h3 h4
    have b1 := (List.getElem?_eq_some_iff.mp h2).1
    have b2 := (List.getElem?_eq_some_iff.mp h4).1
    simp only [List.length_append, List.length_cons, List.length_nil] at b1 b2
    rcases look h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases look h3 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> try omega
    rcases look h2 with ⟨h2, _⟩ | ⟨h2, e⟩ <;> rcases look h4 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> try omega
    · exact h.apart hi h1 h2 h3 h4
    · rw [e]; exact (h.block h1 h3).2.1

theorem Rep.set {lo K A H mem top} (h : Rep lo K A H mem top) {id a i n : Nat} {cells : List Val} {v : Val}
    (ha : A[id]? = some a) (hc : H[id]? = some cells) (hi : i < cells.length) (hv : Enc K A v n) :
    Rep lo K A (H.set id (cells.set i v)) (write mem (a + 1 + i) n) top := by
  have look : ∀ {id' cs}, (H.set id (cells.set i v))[id']? = some cs →
      ∃ cs', H[id']? = some cs' ∧ cs'.length = cs.length ∧
        (id' = id ∧ cs' = cells ∧ cs = cells.set i v ∨ id' ≠ id ∧ cs' = cs) := by
    intro id' cs hh
    rw [List.getElem?_set] at hh
    split at hh
    · next e =>
      subst e
      split at hh
      · cases hh; exact ⟨cells, hc, by simp, .inl ⟨rfl, rfl, rfl⟩⟩
      · cases hh
    · next e => exact ⟨cs, hh, rfl, .inr ⟨Ne.symm e, rfl⟩⟩
  refine ⟨by simp [h.size], h.low, ?_, ?_⟩
  · intro id' a' cs h1 h2
    obtain ⟨cs', h3, h4, h5⟩ := look h2
    obtain ⟨b1, b2, b3, b4⟩ := h.block h1 h3
    refine ⟨b1, by omega, ?_, ?_⟩
    · rw [write_other, b3, h4]
      rcases h5 with ⟨rfl, _⟩ | ⟨h5, rfl⟩
      · cases ha.symm.trans h1; omega
      · rcases Nat.lt_or_gt_of_ne h5 with h6 | h6
        · have := h.apart h6 h1 ha h3 hc; omega
        · have := h.apart h6 ha h1 hc h3; omega
    · intro j w hw
      have hj := (List.getElem?_eq_some_iff.mp hw).1
      rcases h5 with ⟨rfl, rfl, rfl⟩ | ⟨h5, rfl⟩
      · cases ha.symm.trans h1
        rw [List.getElem?_set] at hw
        split at hw
        · next e => subst e; cases hw; rw [write_same]; exact hv
        · next e => rw [write_other _ _ (by omega)]; exact b4 j w hw
      · rw [write_other]
        · exact b4 j w hw
        · rcases Nat.lt_or_gt_of_ne h5 with h6 | h6
          · have := h.apart h6 h1 ha h3 hc; omega
          · have := h.apart h6 ha h1 hc h3; omega
  · intro id' id'' a' a'' cs cs' hi' h1 h2 h3 h4
    obtain ⟨_, h5, h6, _⟩ := look h3
    obtain ⟨_, h7, h8, _⟩ := look h4
    have := h.apart hi' h1 h2 h5 h7; omega

/-! ## Operations as commands

The arguments are in the registers from `r` on, and the value comes to `r`. Register 3 has the first
free address and register 4 has `K`. -/

/-- `r i := r j` -/
def move (i j : Nat) : Cmd := .add i j 0

/-- Put `n` registers from `r` on into the next free cells. -/
def putCells (r : Nat) : Nat → Cmd
  | 0 => .skip
  | n + 1 => .seq (.store 3 r) (.seq (.add 3 3 1) (putCells (r + 1) n))

def opCmd (r : Nat) : Op → Nat → Cmd
  | .add, _ => .seq (.add r r (r + 1)) (.sub r r 4)
  | .sub, _ => .seq (.add r r 4) (.sub r r (r + 1))
  | .eq, _ => .ifLess r (r + 1) (.const r 0) (.ifLess (r + 1) r (.const r 0) (.const r 1))
  | .lt, _ => .ifLess r (r + 1) (.const r 1) (.const r 0)
  | .vectorRef, _ => .all [.sub (r + 1) (r + 1) 4, .add r r (r + 1), .add r r 1, .load r r]
  | .vectorSet, _ => .all [.sub (r + 1) (r + 1) 4, .add r r (r + 1), .add r r 1, .store r (r + 2), .const r 0]
  | .vectorLength, _ => .seq (.load r r) (.add r r 4)
  | .makeVector, _ => .all [.sub r r 4, .store 3 r, move (r + 2) 3, .add 3 3 1, .add (r + 3) 3 r,
      .while 3 (r + 3) (.seq (.store 3 (r + 1)) (.add 3 3 1)), move r (r + 2)]
  | .vector, n => .all [.const (r + n) n, .store 3 (r + n), move (r + n) 3, .add 3 3 1, putCells r n,
      move r (r + n)]
  | .toNumber, _ => .all [.const (r + 1) 0, .load (r + 2) r, .add (r + 2) (r + 2) r,
      .while r (r + 2) (.all [.add (r + 1) (r + 1) (r + 1), .load (r + 3) (r + 2),
        .add (r + 1) (r + 1) (r + 3), .sub (r + 2) (r + 2) 1]),
      .add r (r + 1) 4]
  | .toVector, _ => .all [
      -- the powers of 2 up to the number, from the smallest on
      .sub r r 4, .add (r + 1) r 1, .const (r + 2) 1, .add (r + 3) 3 1,
      .while (r + 2) (r + 1) (.all [.store (r + 3) (r + 2), .add (r + 2) (r + 2) (r + 2),
        .add (r + 3) (r + 3) 1]),
      -- the new first free address, the first cell, and the length
      move (r + 4) (r + 3), .add (r + 1) 3 1, .sub (r + 2) (r + 3) (r + 1), .store 3 (r + 2),
      -- take away the powers, from the largest on
      .while (r + 1) (r + 3) (.all [.sub (r + 3) (r + 3) 1, .load (r + 2) (r + 3),
        .ifLess r (r + 2) (.store (r + 3) 0) (.seq (.sub r r (r + 2)) (.store (r + 3) 1))]),
      move r 3, move 3 (r + 4)]

/-- What every command keeps: registers 0, 1 and 4, and the registers below `r`. -/
structure Ready (K r : Nat) (s : Store) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  shift : s.reg 4 = K
  high : 5 ≤ r

/-- The registers below `r` are as before, but for register 3. -/
def Same (r : Nat) (s s' : Store) : Prop := ∀ i, i < r → i ≠ 3 → s'.reg i = s.reg i

/-- The value `v` is in register `r`, and the heap is `H`. -/
def Ends (lo K r : Nat) (A : List Nat) (s : Store) (v : Val) (H : Heap) (w : Nat) (s' : Store) : Prop :=
  ∃ A', A <+: A' ∧ Rep lo K A' H s'.mem (s'.reg 3) ∧ Enc K A' v (s'.reg r) ∧
    s'.reg 3 ≤ s.reg 3 + w ∧ Same r s s'

end BetterBound.Machines
