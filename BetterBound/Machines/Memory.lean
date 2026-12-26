import BetterBound.Machines.Numbers
/-!
# A memory with any address

The memory of a RAM has a cell for every address 0, 1, 2, ..., and a program may use the cells 5 and
1,000,000,000 without touching the ones between them. In our language a vector of that size would be
too expensive, so the copy keeps the memory as a binary tree: the binary digits of the address, the
lowest first, say which way to go. Reaching a cell takes a constant number of steps for each digit.

No vector is ever changed. Writing to a cell makes the nodes on the way to it again and shares the
rest of the tree.
-/
namespace BetterBound.Machines

/-- A tree with a number at every node. -/
inductive Tree where
  | leaf
  | node (x : Int) (zero one : Tree)

namespace Tree

/-- The number at the top. A place that was never written holds 0. -/
def value : Tree → Int
  | leaf => 0
  | node x _ _ => x
def zero : Tree → Tree
  | leaf => leaf
  | node _ l _ => l
def one : Tree → Tree
  | leaf => leaf
  | node _ _ r => r

/-- The number at the place that the digits lead to. -/
def get (t : Tree) : List Bool → Int
  | [] => t.value
  | false :: a => t.zero.get a
  | true :: a => t.one.get a

/-- Write `y` at the place that the digits lead to. -/
def set (t : Tree) (y : Int) : List Bool → Tree
  | [] => node y t.zero t.one
  | false :: a => node t.value (t.zero.set y a) t.one
  | true :: a => node t.value t.zero (t.one.set y a)

theorem get_leaf (a : List Bool) : leaf.get a = 0 := by
  induction a with
  | nil => rfl
  | cons b a ih => cases b <;> exact ih

theorem get_set (t : Tree) (y : Int) (a b : List Bool) :
    (t.set y a).get b = if a = b then y else t.get b := by
  induction a generalizing t b with
  | nil => cases b with
    | nil => rfl
    | cons d b => cases d <;> rfl
  | cons c a ih => cases b with
    | nil => cases c <;> rfl
    | cons d b => cases c <;> cases d <;> simp [set, get, ih, zero, one]

/-- A tree as a value: `(vector number zero-side one-side)`, and `#f` for a tree with nothing in it. -/
def data : Tree → Data
  | leaf => .bool false
  | node x l r => .vec [.whole x, l.data, r.data]

/-- The memory in which every cell `i` holds what the tree has at the digits of `i`. -/
def Is (t : Tree) (m : Nat → Int) : Prop := ∀ i, t.get (toBits i) = m i

end Tree

/-- The digits determine the number. -/
theorem ofBits_go (f n : Nat) (h : n ≤ f) : ofBits (toBits.go f n) = n := by
  induction f generalizing n with
  | zero => simp [toBits.go, ofBits]; omega
  | succ f ih =>
    simp only [toBits.go]; split
    · next h0 => simp [ofBits, h0]
    · next h0 =>
      rw [ofBits, ih _ (by omega)]
      by_cases h1 : n % 2 = 1 <;> simp [h1] <;> omega

theorem toBits_inj {a b : Nat} : toBits a = toBits b ↔ a = b :=
  ⟨fun h => by
    have := congrArg ofBits h
    rwa [toBits, toBits, ofBits_go _ _ (Nat.le_refl _), ofBits_go _ _ (Nat.le_refl _)] at this,
   fun h => h ▸ rfl⟩

/-- Cell `i` of the memory `m` becomes `y`. -/
def write {α : Type} (m : Nat → α) (i : Nat) (y : α) : Nat → α := fun j => if j = i then y else m j

theorem write_apply {α : Type} (m : Nat → α) (i : Nat) (y : α) (j : Nat) :
    write m i y j = if j = i then y else m j := rfl

theorem Tree.Is.write {t : Tree} {m : Nat → Int} (h : t.Is m) (i : Nat) (y : Int) :
    (t.set y (toBits i)).Is (write m i y) := fun j => by
  rw [get_set, Machines.write, h j]; simp only [toBits_inj, eq_comm]

/-- The procedures, which come after the ones of `Digits.digits`. -/
def treeProcedures : Program := procedures!
  "digit rest differ? same? smaller? drop-zeros turn-round more? plus minus signed add-signed
   add subtract equal less" "
; a node is (vector number zero-side one-side), and #f where nothing was written yet.
; A number is (vector negative? digits), so 0 is (vector #f #f).
(define (value t) (if t (vector-ref t 0) (vector #f #f)))
(define (zero-side t) (if t (vector-ref t 1) #f))
(define (one-side t) (if t (vector-ref t 2) #f))

; the number at the address with the digits a
(define (find t a)
  (if a
      (if (vector-ref a 0)
          (find (one-side t) (vector-ref a 1))
          (find (zero-side t) (vector-ref a 1)))
      (value t)))

; go back up to the top. The way is a list of (vector digit number other-side way)
(define (climb t way)
  (if way
      (if (vector-ref way 0)
          (climb (vector (vector-ref way 1) (vector-ref way 2) t) (vector-ref way 3))
          (climb (vector (vector-ref way 1) t (vector-ref way 2)) (vector-ref way 3)))
      t))

; write y at the address with the digits a
(define (put t a y way)
  (if a
      (if (vector-ref a 0)
          (put (one-side t) (vector-ref a 1) y (vector #t (value t) (zero-side t) way))
          (put (zero-side t) (vector-ref a 1) y (vector #f (value t) (one-side t) way)))
      (climb (vector y (zero-side t) (one-side t)) way)))"

/-- Arithmetic on digits, and a memory. -/
def tools : Program := Digits.digits ++ treeProcedures

theorem does_value (t : Tree) : Does tools 16 [t.data] (.whole t.value) 10 := by
  cases t <;> does <;> decide

theorem does_zero (t : Tree) : Does tools 17 [t.data] t.zero.data 10 := by
  cases t <;> does <;> decide

theorem does_one (t : Tree) : Does tools 18 [t.data] t.one.data 10 := by
  cases t <;> does <;> decide

theorem does_find (a : List Bool) : ∀ t : Tree,
    Does tools 19 [t.data, .digits a] (.whole (t.get a)) (40 * a.length + 20) := by
  induction a with
  | nil =>
    intro t; does [does_value t]; decide
  | cons b a ih =>
    intro t
    cases b <;> does [does_zero t, does_one t, ih _] <;> simp only [List.length_cons] <;> omega

/-- The way back up: for each node, the digit that was taken, its number, and its other side. -/
def wayData : List (Bool × Int × Tree) → Data
  | [] => .bool false
  | (b, x, o) :: w => .vec [.bool b, .whole x, o.data, wayData w]

/-- The whole tree, given one part of it and the way back up from there. -/
def up (t : Tree) : List (Bool × Int × Tree) → Tree
  | [] => t
  | (false, x, o) :: w => up (.node x t o) w
  | (true, x, o) :: w => up (.node x o t) w

theorem does_climb (w : List (Bool × Int × Tree)) : ∀ t : Tree,
    Does tools 20 [t.data, wayData w] (up t w).data (40 * w.length + 20) := by
  induction w with
  | nil => intro t; does; decide
  | cons s w ih =>
    intro t
    obtain ⟨b, x, o⟩ := s
    cases b with
    | false =>
      does [ih (.node x t o)]
      simp only [List.length_cons, List.length_nil]; omega
    | true =>
      does [ih (.node x o t)]
      simp only [List.length_cons, List.length_nil]; omega

theorem does_put_way (y : Int) (a : List Bool) : ∀ (t : Tree) (w : List (Bool × Int × Tree)),
    Does tools 21 [t.data, .digits a, .whole y, wayData w] (up (t.set y a) w).data
      (120 * a.length + 40 * w.length + 80) := by
  induction a with
  | nil =>
    intro t w
    does [does_zero t, does_one t, does_climb w (.node y t.zero t.one)]
    simp only [List.length_cons, List.length_nil]; omega
  | cons b a ih =>
    intro t w
    cases b with
    | false =>
      does [does_zero t, does_one t, does_value t, ih t.zero ((false, t.value, t.one) :: w)]
      simp only [List.length_cons, List.length_nil]; omega
    | true =>
      does [does_zero t, does_one t, does_value t, ih t.one ((true, t.value, t.zero) :: w)]
      simp only [List.length_cons, List.length_nil]; omega

theorem does_put (t : Tree) (a : List Bool) (y : Int) :
    Does tools 21 [t.data, .digits a, .whole y, .bool false] (t.set y a).data
      (120 * a.length + 80) := does_put_way y a t []

/-! ## Filling the memory at the start -/

/-- Put a list of numbers into the cells `i`, `i + 1`, and so on. -/
def fill : Program := procedures!
  "digit rest differ? same? smaller? drop-zeros turn-round more? plus minus signed add-signed
   add subtract equal less value zero-side one-side find climb put" "
(define (fill numbers i mem)
  (if numbers
      (fill (vector-ref numbers 1)
            (add i (vector #f (vector #t #f)))
            (put mem (vector-ref i 1) (vector-ref numbers 0) #f))
      mem))"

/-- The tree `t` after writing `x` to the cells from `i` on. -/
def filled (t : Tree) (i : Nat) : List Int → Tree
  | [] => t
  | a :: x => filled (t.set a (toBits i)) (i + 1) x

theorem filled_get (x : List Int) : ∀ (t : Tree) (i j : Nat), (filled t i x).get (toBits j) =
    if j < i then t.get (toBits j) else x.getD (j - i) (t.get (toBits j)) := by
  induction x with
  | nil => intro t i j; simp [filled]
  | cons a x ih =>
    intro t i j
    rw [filled, ih]
    simp only [Tree.get_set, toBits_inj]
    by_cases h1 : j < i
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega)]
    · by_cases h2 : j = i
      · subst h2; simp
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right (by omega),
          show j - i = (j - (i + 1)) + 1 by omega, List.getD_cons_succ]

theorem does_fill (N : Nat) (x : List Int) : ∀ (t : Tree) (i : Nat), i + x.length ≤ N →
    Does (tools ++ fill) 22 [.list (x.map .whole), .whole i, t.data] (filled t i x).data
      (x.length * (300 * N.log2 + 700) + 10) := by
  induction x with
  | nil => intro t i _; does; simp
  | cons a x ih =>
    intro t i hi
    rw [List.length_cons] at hi
    have h1 := ih (t.set a (toBits i)) (i + 1) (by omega)
    have h2 := ((does_add i 1).append treeProcedures).append fill
    have h3 := (does_put t (toBits i) a).append fill
    have h4 : longest i 1 (i + 1) ≤ N.log2 := longest_log (by omega) (by omega) (by omega)
    have h5 := Nat.le_trans (length_toBits_le i) (Nat.succ_le_succ (log2_mono (show i ≤ N by omega)))
    does [h1, h2, h3]
    have h6 : (a :: x).length * (300 * N.log2 + 700) =
      x.length * (300 * N.log2 + 700) + (300 * N.log2 + 700) := by rw [List.length_cons, Nat.succ_mul]
    rw [h6]
    simp only [List.length_cons, List.length_nil]
    omega

end BetterBound.Machines
