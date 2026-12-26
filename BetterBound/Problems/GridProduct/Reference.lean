import BetterBound.Reader
import BetterBound.Problems.GridProduct.Task

/-!
# The reference program for `grid-product`

It works out the product one cell at a time. For the cell in row i, column j it goes along row i
of the first grid and down column j of the second, and keeps track of whether the number of
places where both have `#t` is odd. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.GridProduct

/-- The reference program. -/
def reference : Program := scheme! "
(define (both? x y)
  (if x y #f))

(define (differ? x y)
  (if x (if y #f #t) y))

; go along the row and down column j of b from place l: is the number of
; places where both have #t odd?
(define (cell row b j l odd)
  (if (< l (vector-length row))
      (cell row b j (+ l 1)
        (differ? odd (both? (vector-ref row l) (vector-ref (vector-ref b l) j))))
      odd))

; the row times each column of b, from column j on
(define (fill-row row b new j)
  (if (< j (vector-length new))
      (begin
        (vector-set! new j (cell row b j 0 #f))
        (fill-row row b new (+ j 1)))
      new))

; each row of a times b, from row i on
(define (fill-grid a b new i)
  (if (< i (vector-length a))
      (let* ((row (fill-row (vector-ref a i) b (make-vector (vector-length a) #f) 0)))
        (vector-set! new i row)
        (fill-grid a b new (+ i 1)))
      new))

(define (grid-product a b)
  (fill-grid a b (make-vector (vector-length a) #f) 0))"

variable {k : Nat}

/-- Whether the first `l` places of row `i` and column `j` have an odd number of matches. -/
def oddUpTo (a b : Grid k) (i j : Fin k) (l : Nat) : Bool :=
  ((List.finRange k).take l).countP (fun l => a i l && b l j) % 2 = 1

theorem oddUpTo_succ (a b : Grid k) (i j : Fin k) (l : Nat) (h : l < k) :
    oddUpTo a b i j (l + 1) = (oddUpTo a b i j l ^^ (a i ⟨l, h⟩ && b ⟨l, h⟩ j)) := by
  have ht : (List.finRange k).take (l + 1) = (List.finRange k).take l ++ [⟨l, h⟩] := by
    rw [List.take_add_one]; simp [h]
  simp only [oddUpTo, ht, List.countP_append, List.countP_singleton]
  generalize ((List.finRange k).take l).countP _ = c
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
    cases (a i ⟨l, h⟩ && b ⟨l, h⟩ j) <;> simp [Nat.add_mod, hc]

theorem oddUpTo_all (a b : Grid k) (i j : Fin k) : oddUpTo a b i j k = product a b i j := by
  rw [oddUpTo, List.take_of_length_le (by simp)]; rfl

/-! ## Grids in the heap -/

/-- The cells of a row of `g`. -/
def rowVals (g : Grid k) (i : Fin k) : List Val := (List.ofFn (g i)).map .bool

@[simp, wp] theorem length_rowVals (g : Grid k) (i) : (rowVals g i).length = k := by simp [rowVals]

theorem get_rowVals (g : Grid k) (i) (j : Nat) (h : j < k) :
    (rowVals g i)[j]? = some (.bool (g i ⟨j, h⟩)) := by simp [rowVals, h]

/-- In the heap `H`, vector `id` holds the grid `g`. -/
def Holds (H : Heap) (id : Nat) (g : Grid k) : Prop :=
  ∃ cells, H[id]? = some cells ∧ cells.length = k ∧
    ∀ i : Fin k, ∃ r, cells[i.val]? = some (.vec r) ∧ H[r]? = some (rowVals g i)

theorem Holds.append {H : Heap} {id} {g : Grid k} (h : Holds H id g) (H') : Holds (H ++ H') id g := by
  obtain ⟨cells, h1, h2, h3⟩ := h
  exact ⟨cells, keep h1 _, h2, fun i => (h3 i).imp fun r hr => ⟨hr.1, keep hr.2 _⟩⟩

theorem eq_of_showsAll_bools {h : Heap} : ∀ {l : List Bool} {vs : List Val},
    ShowsAll h vs (l.map .bool) → vs = l.map .bool
  | [], _, hs => hs
  | _ :: _, _, ⟨_, _, h1, h2, h3⟩ => by rw [h1, h2, eq_of_showsAll_bools h3]; rfl

theorem showsAll_get {h : Heap} : ∀ {vs : List Val} {ds : List Data}, vs.length = ds.length →
    (∀ (i : Nat) v d, vs[i]? = some v → ds[i]? = some d → Shows h v d) → ShowsAll h vs ds
  | [], [], _, _ => rfl
  | v :: vs, d :: ds, hl, hs => ⟨v, vs, rfl, hs 0 v d rfl rfl,
      showsAll_get (by simpa using hl) fun i v d h1 h2 => hs (i + 1) v d (by simpa) (by simpa)⟩

theorem holds_iff {H : Heap} {v : Val} {g : Grid k} :
    Shows H v (gridData g) ↔ ∃ id, v = .vec id ∧ Holds H id g := by
  simp only [gridData, Shows]
  constructor
  · rintro ⟨id, cells, h1, h2, h3⟩
    refine ⟨id, h1, cells, h2, by simpa using h3.length, fun i => ?_⟩
    obtain ⟨v, h4, h5⟩ := h3.get (i := i.val) (d := .bits (List.ofFn (g i))) (by simp)
    simp only [Shows] at h5
    obtain ⟨r, c, rfl, h6, h7⟩ := h5
    refine ⟨r, h4, ?_⟩
    rw [h6, eq_of_showsAll_bools h7]; rfl
  · rintro ⟨id, h1, cells, h2, h3, h4⟩
    refine ⟨id, cells, h1, h2, showsAll_get (by simpa using h3) fun i v d h5 h6 => ?_⟩
    have hi : i < k := by have := (List.getElem?_eq_some_iff.mp h5).1; omega
    obtain ⟨r, h7, h8⟩ := h4 ⟨i, hi⟩
    simp only [h7, Option.some.injEq] at h5
    simp only [List.getElem?_ofFn, hi, dite_true, Option.some.injEq] at h6
    subst h5 h6
    exact ⟨r, _, rfl, h8, showsAll_bools _ _⟩

/-! ## The program does that -/

theorem differ_spec (x y : Bool) (s : State) : Calls reference 1 [.bool x, .bool y] s fun v s' =>
    v = .bool (x ^^ y) ∧ s'.heap = s.heap ∧ s'.steps ≤ s.steps + 4 := by
  cases x <;> cases y <;> enter <;> simp

theorem both_spec (x y : Bool) (s : State) : Calls reference 0 [.bool x, .bool y] s fun v s' =>
    v = .bool (x && y) ∧ s'.heap = s.heap ∧ s'.steps ≤ s.steps + 3 := by
  cases x <;> enter <;> simp

section
variable {H : Heap} {ida idb : Nat} {a b : Grid k}

/-- What one place costs in `cell`, on grids of size `k`. -/
def perPlace (k : Nat) : Nat := 34 + 2 * k.log2

theorem cell_spec (i j : Fin k) (r : Nat) (hr : H[r]? = some (rowVals a i)) (hb : Holds H idb b)
    (n : Nat) : ∀ (l t : Nat), l + n = k →
    Calls reference 2 [.vec r, .vec idb, .int j.val, .int l, .bool (oddUpTo a b i j l)] ⟨H, t⟩
      fun v s => v = .bool (product a b i j) ∧ s.heap = H ∧
        s.steps ≤ t + n * perPlace k + k.log2 + 8 := by
  obtain ⟨cells, h1, h2, h3⟩ := hb
  induction n with
  | zero =>
    intro l t hl
    obtain rfl : l = k := by omega
    have : shorter l l ≤ l.log2 := shorter_log (by omega)
    enter [hr, Nat.lt_irrefl, oddUpTo_all]
    omega
  | succ n ih =>
    intro l t hl
    have hl' : l < k := by omega
    obtain ⟨r', h4, h5⟩ := h3 ⟨l, hl'⟩
    have hc1 : shorter l k ≤ k.log2 := shorter_log (by omega)
    have hc2 : longest l 1 (l + 1 : Nat) ≤ k.log2 := longest_log (by omega) (by omega) (by omega)
    have hm : (n + 1) * perPlace k = n * perPlace k + (34 + 2 * k.log2) := Nat.succ_mul ..
    simp only at h4
    enter [hr, h1, h4, h5, hl', get_rowVals _ _ _ hl', get_rowVals _ _ _ j.isLt]
    refine (both_spec _ _ _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, hs⟩
    step
    refine (differ_spec _ _ _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, hs'⟩
    step
    rw [← oddUpTo_succ]
    refine (ih (l + 1) _ (by omega)).mono fun v s ⟨h6, h7, h8⟩ => ⟨h6, h7, ?_⟩
    simp only at hs hs'; omega

/-- What one cell of the product costs. -/
def perCell (k : Nat) : Nat := k * perPlace k + 35 + 3 * k.log2

theorem fillRow_spec (i : Fin k) (r : Nat) (hr : H[r]? = some (rowVals a i)) (hb : Holds H idb b)
    (n : Nat) : ∀ (j t : Nat) (new : List Val), j + n = k → new.length = k →
    (∀ m (h : m < k), m < j → new[m]? = some (.bool (product a b i ⟨m, h⟩))) →
    Calls reference 3 [.vec r, .vec idb, .vec H.length, .int j] ⟨H ++ [new], t⟩
      fun v s => v = .vec H.length ∧ s.heap = H ++ [rowVals (product a b) i] ∧
        s.steps ≤ t + n * perCell k + k.log2 + 8 := by
  induction n with
  | zero =>
    intro j t new hj hn hc
    have : shorter j k ≤ k.log2 := shorter_log (by omega)
    enter [hn, show ¬ j < k by omega]
    refine ⟨?_, by omega⟩
    congr 2
    apply List.ext_getElem?
    intro m
    by_cases hm : m < k
    · rw [hc m hm (by omega), get_rowVals _ _ _ hm]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  | succ n ih =>
    intro j t new hj hn hc
    have hj' : j < k := by omega
    have hc1 : shorter j k ≤ k.log2 := shorter_log (by omega)
    have hc2 : longest j 1 (j + 1 : Nat) ≤ k.log2 := longest_log (by omega) (by omega) (by omega)
    have hm : (n + 1) * perCell k = n * perCell k + (k * perPlace k + 35 + 3 * k.log2) :=
      Nat.succ_mul ..
    enter [hn, hj']
    refine (cell_spec i ⟨j, hj'⟩ r (keep hr [new]) (hb.append [new]) k 0 _ (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, hs⟩
    step [hn, hj']
    refine (ih (j + 1) _ _ (by omega) (by simpa using hn) fun m h hm => ?_).mono
      fun v s ⟨h6, h7, h8⟩ => ⟨h6, h7, by simp only at hs; omega⟩
    rw [List.getElem?_set]
    split
    · next e => subst e; simp [hn, hj']
    · exact hc m h (by omega)

/-- What one row of the product costs. -/
def perRow (k : Nat) : Nat := k * perCell k + k + 35 + 3 * k.log2

theorem fillGrid_spec (ha : Holds H ida a) (hb : Holds H idb b) (n : Nat) :
    ∀ (i t : Nat) (new : List Val) (R : Heap), i + n = k → new.length = k → R.length = i →
    (∀ m (h : m < k), m < i → new[m]? = some (.vec (H.length + 1 + m)) ∧
      R[m]? = some (rowVals (product a b) ⟨m, h⟩)) →
    Calls reference 4 [.vec ida, .vec idb, .vec H.length, .int i] ⟨H ++ new :: R, t⟩
      fun v s => v = .vec H.length ∧ Holds s.heap H.length (product a b) ∧
        s.steps ≤ t + n * perRow k + k.log2 + 8 := by
  have hget (new : List Val) (R : Heap) : (H ++ new :: R)[H.length]? = some new := by simp
  induction n with
  | zero =>
    intro i t new R hi hn hR hc
    obtain ⟨cells, h1, h2, -⟩ := ha
    have : shorter i k ≤ k.log2 := shorter_log (by omega)
    enter [keep h1, h2, show ¬ i < k by omega]
    refine ⟨⟨new, hget _ _, hn, fun m => ?_⟩, by omega⟩
    obtain ⟨h3, h4⟩ := hc m m.isLt (by omega)
    refine ⟨_, h3, ?_⟩
    rw [List.getElem?_append_right (by omega), show H.length + 1 + m.val - H.length = m.val + 1 by omega]
    exact h4
  | succ n ih =>
    intro i t new R hi hn hR hc
    have hi' : i < k := by omega
    obtain ⟨cells, h1, h2, h3⟩ := id ha
    obtain ⟨r, h4, h5⟩ := h3 ⟨i, hi'⟩
    simp only at h4
    have hc1 : shorter i k ≤ k.log2 := shorter_log (by omega)
    have hc2 : longest i 1 (i + 1 : Nat) ≤ k.log2 := longest_log (by omega) (by omega) (by omega)
    have hm : (n + 1) * perRow k = n * perRow k + (k * perCell k + k + 35 + 3 * k.log2) :=
      Nat.succ_mul ..
    enter [keep h1, h2, hi', h4]
    refine (fillRow_spec ⟨i, hi'⟩ r (keep h5 _) (hb.append _) k 0 _ _ (by omega) (by simp)
      (fun m h hm => absurd hm (by omega))).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, hs⟩
    step [keep (hget _ _), hn, hi']
    rw [show (H ++ new :: R ++ [rowVals (product a b) ⟨i, hi'⟩]).set H.length
      (new.set i (.vec (H ++ new :: R).length)) =
        H ++ new.set i (.vec (H.length + 1 + i)) :: (R ++ [rowVals (product a b) ⟨i, hi'⟩]) by
      simp [hR, Nat.add_comm, Nat.add_left_comm]]
    refine (ih (i + 1) _ _ _ (by omega) (by simpa using hn) (by simp [hR]) fun m h hm => ?_).mono
      fun v s ⟨h6, h7, h8⟩ => ⟨h6, h7, by simp only at hs; omega⟩
    by_cases e : m = i
    · subst e; exact ⟨List.getElem?_set_self (by omega), by simp [← hR]⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by omega)]
      exact hc m h (by omega)
end

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (a b : Grid k) : reference.Answers (args a b) fun d n =>
    Correct a b d ∧ n ≤ k * perRow k + k + k.log2 + 15 := by
  obtain ⟨-, hs⟩ := putAll_spec (args a b) []
  simp only [args, ShowsAll] at hs
  obtain ⟨_, _, h, ha, _, _, rfl, hb, rfl⟩ := hs
  obtain ⟨ida, rfl, ha'⟩ := holds_iff.mp ha
  obtain ⟨idb, rfl, hb'⟩ := holds_iff.mp hb
  simp only [Program.Answers, args, h]
  generalize (putAll [gridData a, gridData b] []).2 = H at ha' hb'
  show Calls reference 5 _ _ _
  obtain ⟨cells, h1, h2, -⟩ := id ha'
  enter [h1, h2]
  refine (fillGrid_spec ha' hb' k 0 _ _ [] (by omega) (by simp) rfl
    (fun m h hm => absurd hm (by omega))).mono fun v s ⟨h6, h7, h8⟩ =>
      ⟨_, holds_iff.mpr ⟨_, h6, h7⟩, rfl, by omega⟩

end BetterBound.Problems.GridProduct
