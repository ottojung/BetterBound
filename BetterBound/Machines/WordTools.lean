import BetterBound.Machines.Memory
/-!
# Arithmetic on machine words

A word of `w` binary digits is kept as a whole number, `(vector #f digits)`, and the word length as
a list of `w` marks. The procedures below cut a number down to `w` digits, combine two words digit
by digit, shift a word by any distance, and multiply two words the way it is done on paper.
-/
namespace BetterBound.Machines

/-! ## Digits and numbers -/

theorem ofBits_append (a b : List Bool) : ofBits (a ++ b) = ofBits a + 2 ^ a.length * ofBits b := by
  induction a with
  | nil => simp [ofBits]
  | cons d a ih =>
    simp only [List.cons_append, ofBits, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_right_comm, Nat.mul_comm (2 ^ a.length * ofBits b) 2]
    simp only [← Nat.mul_assoc]; omega

theorem ofBits_toBits (n : Nat) : ofBits (toBits n) = n := ofBits_go n n (Nat.le_refl _)

theorem testBit_ofBits (a : List Bool) : ∀ i, (ofBits a).testBit i = a.getD i false := by
  induction a with
  | nil => simp [ofBits]
  | cons d a ih =>
    intro i
    cases i with
    | zero => cases d <;> simp [ofBits, Nat.testBit_zero] <;> omega
    | succ i =>
      rw [Nat.testBit_succ, show ofBits (d :: a) / 2 = ofBits a by cases d <;> simp [ofBits] <;> omega,
        ih]; rfl

theorem getD_toBits (n i : Nat) : (toBits n).getD i false = n.testBit i := by
  rw [← testBit_ofBits, ofBits_toBits]

theorem ofBits_replicate (k : Nat) : ofBits (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ofBits, ih]

theorem ofBits_take (a : List Bool) (k : Nat) : ofBits (a.take k) = ofBits a % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_ofBits, Nat.testBit_mod_two_pow, testBit_ofBits]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases h : i < k <;> simp [h]

theorem ofBits_drop (a : List Bool) (k : Nat) : ofBits (a.drop k) = ofBits a >>> k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_ofBits, Nat.testBit_shiftRight, testBit_ofBits]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem under_eq (l : List Bool) : ∀ n, Digits.under l n = ofBits l.reverse + 2 ^ l.length * n := by
  induction l with
  | nil => intro n; simp [Digits.under, ofBits]
  | cons d l ih =>
    intro n
    rw [Digits.under, ih, List.reverse_cons, ofBits_append]
    simp only [List.length_reverse, List.length_cons, ofBits, Nat.pow_succ, Nat.mul_zero, Nat.add_zero,
      Nat.mul_add]
    rw [Nat.mul_assoc]; omega

theorem toBits_ofBits (a : List Bool) : toBits (ofBits (a ++ [true])) = a ++ [true] := by
  have hp : ∀ a : List Bool, 0 < ofBits (a ++ [true]) := fun a => by
    rw [ofBits_append]; exact Nat.lt_of_lt_of_le (Nat.two_pow_pos a.length) (by simp [ofBits])
  induction a with
  | nil => rfl
  | cons d a ih =>
    have := hp (d :: a)
    rw [List.cons_append] at this ⊢
    rw [Digits.toBits_eq, ite_eq_right (by omega),
      show ofBits (d :: (a ++ [true])) / 2 = ofBits (a ++ [true]) by
        cases d <;> simp [ofBits] <;> omega, ih]
    congr 1
    cases d <;> simp [ofBits] <;> omega

/-- Without the 0s on top, a pile holds the binary digits of its number. -/
theorem drop_reverse (l : List Bool) :
    (l.dropWhile (!·)).reverse = toBits (ofBits l.reverse) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    cases d with
    | false => simpa [ofBits_append, ofBits] using ih
    | true => simp [toBits_ofBits]

/-! ## The procedures -/

def wordProcedures : Program := procedures!
  "digit rest differ? same? smaller? drop-zeros turn-round more? plus minus signed add-signed
   add subtract equal less value zero-side one-side find climb put fill" "
; the number whose digits are on a pile, the highest on top
(define (from-pile pile) (vector #f (turn-round (drop-zeros pile) #f)))

; put the first digits of a on the pile, as many as there are marks in w
(define (keep a w pile)
  (if w
      (if a
          (keep (vector-ref a 1) (vector-ref w 1) (vector (vector-ref a 0) pile))
          pile)
      pile))

; the lowest digits of a number, as many as there are marks in w
(define (low x w) (from-pile (keep (vector-ref x 1) w #f)))

; go through a and b together. A place gets `equal` where both have a 1, `different` where only
; one has, and 0 where none has
(define (mix a b both one pile)
  (if (if a #t (if b #t #f))
      (mix (rest a) (rest b) both one
           (vector (if (digit a) (if (digit b) both one) (if (digit b) one #f)) pile))
      pile))
(define (combine x y both one) (from-pile (mix (vector-ref x 1) (vector-ref y 1) both one #f)))

; put a 0 below the digits of a for each mark in n
(define (pad n a) (if n (pad (vector-ref n 1) (vector #f a)) a))
; leave out a digit of a for each mark in n
(define (skip n a) (if n (skip (vector-ref n 1) (rest a)) a))
; two marks for each mark in n
(define (double n marks) (if n (double (vector-ref n 1) (vector #t (vector #t marks))) marks))
; has n fewer marks than w?
(define (shorter? n w)
  (if w (if n (shorter? (vector-ref n 1) (vector-ref w 1)) #t) #f))

; shift the digits a by the number with the digits b. In each round n has twice as many marks as in
; the one before, and the next digit of b says whether to shift by that many places
(define (shift up a b n w)
  (if b
      (if (shorter? n w)
          (shift up
                 (if (vector-ref b 0) (if up (pad n a) (skip n a)) a)
                 (vector-ref b 1) (double n #f) w)
          #f)
      a))
(define (shifted up x y w)
  (low (vector #f (shift up (vector-ref x 1) (vector-ref y 1) (vector #t #f) w)) w))

; x times the number whose digits are on the pile, plus so-far doubled once for each of them
(define (times x pile w so-far)
  (if pile
      (times x (vector-ref pile 1) w
             (low (add (add so-far so-far) (if (vector-ref pile 0) x (vector #f #f))) w))
      so-far))
(define (product x y w) (times x (keep (vector-ref y 1) w #f) w (vector #f #f)))"

/-- Everything that programs need to copy a word RAM. -/
def wordTools : Program := (tools ++ fill) ++ wordProcedures

/-! ## What they do -/

/-- A list of `n` marks. -/
def _root_.BetterBound.Data.marks (n : Nat) : Data := .digits (List.replicate n true)

theorem marks_succ (n : Nat) : Data.marks (n + 1) = .vec [.bool true, .marks n] := by
  simp [Data.marks, Data.digits, Data.list, List.replicate_succ]

theorem digits_cons (b : Bool) (l : List Bool) :
    Data.digits (b :: l) = .vec [.bool b, .digits l] := rfl

/-- A word as a value. -/
abbrev _root_.BetterBound.Data.nat (n : Nat) : Data := .whole (n : Int)

theorem nat_eq (n : Nat) : Data.nat n = .vec [.bool false, .digits (toBits n)] := by
  simp only [Data.whole, Int.natAbs_natCast]
  rw [decide_eq_false (by omega)]

theorem does_digit (a : List Bool) : Does Digits.digits 0 [.digits a] (.bool (a.headD false)) 10 := by
  cases a <;> does <;> decide
theorem does_rest (a : List Bool) : Does Digits.digits 1 [.digits a] (.digits a.tail) 10 := by
  cases a <;> does <;> decide

theorem does_digit' (a : List Bool) : Does wordTools 0 [.digits a] (.bool (a.headD false)) 10 :=
  (((does_digit a).append _).append _).append _
theorem does_rest' (a : List Bool) : Does wordTools 1 [.digits a] (.digits a.tail) 10 :=
  (((does_rest a).append _).append _).append _

theorem does_drop (l : List Bool) :
    Does Digits.digits 5 [.digits l] (.digits (l.dropWhile (!·))) (20 * l.length + 10) := by
  induction l with
  | nil => does; decide
  | cons b l ih =>
    cases b with
    | false => does [ih]; simp only [List.length_cons]; omega
    | true => does; simp only [List.length_cons]; omega

theorem does_turn (l : List Bool) : ∀ a : List Bool,
    Does Digits.digits 6 [.digits l, .digits a] (.digits (l.reverse ++ a)) (20 * l.length + 10) := by
  induction l with
  | nil => intro a; does; simp
  | cons b l ih =>
    intro a
    rw [List.reverse_cons, List.append_assoc]
    does [ih (b :: a)]
    simp only [List.length_cons, List.length_nil]; omega

theorem length_dropWhile (l : List Bool) : (l.dropWhile (!·)).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp; omega

theorem does_from_pile (l : List Bool) :
    Does wordTools 23 [.digits l] (.nat (ofBits l.reverse)) (40 * l.length + 40) := by
  have h1 := (((does_drop l).append treeProcedures).append fill).append wordProcedures
  have h2 := (((does_turn (l.dropWhile (!·)) []).append treeProcedures).append fill).append wordProcedures
  rw [List.append_nil, drop_reverse] at h2
  have := length_dropWhile l
  rw [nat_eq]
  does [h1, h2]
  simp only [List.length_cons, List.length_nil]; omega

theorem does_keep (a : List Bool) : ∀ (n : Nat) (l : List Bool),
    Does wordTools 24 [.digits a, .marks n, .digits l] (.digits ((a.take n).reverse ++ l))
      (30 * min a.length n + 10) := by
  induction a with
  | nil =>
    intro n l
    cases n with
    | zero => does; simp
    | succ n => rw [marks_succ]; does; simp
  | cons b a ih =>
    intro n l
    cases n with
    | zero => does; simp
    | succ n =>
      rw [marks_succ, digits_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc]
      does [ih n (b :: l)]
      simp only [List.length_cons, List.length_nil]; omega

/-- Everything that is cut off is above `2 ^ w`. -/
theorem does_low (a : List Bool) (w : Nat) : Does wordTools 25 [.vec [.bool false, .digits a], .marks w]
    (.nat (ofBits a % 2 ^ w)) (70 * w + 60) := by
  have h1 := does_keep a w []
  have h2 := does_from_pile (a.take w).reverse
  rw [List.append_nil] at h1
  rw [List.reverse_reverse, ofBits_take, List.length_reverse, List.length_take] at h2
  does [h1, h2]
  omega

/-- What `mix` puts on the pile. -/
def mixed (both one : Bool) : List Bool → List Bool → List Bool
  | [], [] => []
  | a :: as, [] => (if a then one else false) :: mixed both one as []
  | [], b :: bs => (if b then one else false) :: mixed both one [] bs
  | a :: as, b :: bs =>
    (if a then if b then both else one else if b then one else false) :: mixed both one as bs

theorem mixed_getD (both one : Bool) (a b : List Bool) (i : Nat) : (mixed both one a b).getD i false =
    if a.getD i false then if b.getD i false then both else one
    else if b.getD i false then one else false := by
  induction a, b using mixed.induct generalizing i with
  | case1 => simp [mixed]
  | case2 a as ih => cases i with
    | zero => simp [mixed]
    | succ i => simpa [mixed] using ih i
  | case3 b bs ih => cases i with
    | zero => simp [mixed]
    | succ i => simpa [mixed] using ih i
  | case4 a as b bs ih => cases i with
    | zero => simp [mixed]
    | succ i => simpa [mixed] using ih i

theorem mixed_length (both one : Bool) (a b : List Bool) :
    (mixed both one a b).length = max a.length b.length := by
  induction a, b using mixed.induct with
  | case1 => simp [mixed]
  | case2 a as ih => simp [mixed, ih]
  | case3 b bs ih => simp [mixed, ih]
  | case4 a as b bs ih => simp [mixed, ih]

theorem does_mix (both one : Bool) (a b : List Bool) : ∀ l : List Bool,
    Does wordTools 26 [.digits a, .digits b, .bool both, .bool one, .digits l]
      (.digits ((mixed both one a b).reverse ++ l)) (100 * max a.length b.length + 20) := by
  induction a, b using mixed.induct with
  | case1 =>
    intro l; rw [mixed, List.reverse_nil, List.nil_append]; does; simp
  | case2 a as ih =>
    intro l
    have h1 := does_digit' (a :: as)
    have h2 := does_rest' (a :: as)
    have h3 := does_digit' []
    have h4 := does_rest' []
    rw [mixed, List.reverse_cons, List.append_assoc]
    have ih := ih ((if a then one else false) :: l)
    cases a <;> (does [h1, h2, h3, h4, ih]; simp only [List.length_cons, List.length_nil]; omega)
  | case3 b bs ih =>
    intro l
    have h1 := does_digit' (b :: bs)
    have h2 := does_rest' (b :: bs)
    have h3 := does_digit' []
    have h4 := does_rest' []
    rw [mixed, List.reverse_cons, List.append_assoc]
    have ih := ih ((if b then one else false) :: l)
    cases b <;> (does [h1, h2, h3, h4, ih]; simp only [List.length_cons, List.length_nil]; omega)
  | case4 a as b bs ih =>
    intro l
    have h1 := does_digit' (a :: as)
    have h2 := does_rest' (a :: as)
    have h3 := does_digit' (b :: bs)
    have h4 := does_rest' (b :: bs)
    rw [mixed, List.reverse_cons, List.append_assoc]
    have ih := ih ((if a then if b then both else one else if b then one else false) :: l)
    cases a <;> cases b <;>
      (does [h1, h2, h3, h4, ih]; simp only [List.length_cons, List.length_nil]; omega)

/-- `(combine x y both one)` for any way to combine two digits that gives 0 for two 0s. -/
theorem does_combine (both one : Bool) (x y z w : Nat) (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hz : ∀ i, z.testBit i = if x.testBit i then if y.testBit i then both else one
      else if y.testBit i then one else false) :
    Does wordTools 27 [.nat x, .nat y, .bool both, .bool one] (.nat z) (140 * w + 100) := by
  have h1 := does_mix both one (toBits x) (toBits y) []
  have h2 := does_from_pile (mixed both one (toBits x) (toBits y)).reverse
  have h3 : ofBits (mixed both one (toBits x) (toBits y)) = z := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [testBit_ofBits, mixed_getD, getD_toBits, getD_toBits, hz]
  rw [List.append_nil] at h1
  rw [List.reverse_reverse, h3, List.length_reverse, mixed_length] at h2
  have hl : ∀ {x : Nat}, x < 2 ^ w → (toBits x).length ≤ w := fun {x} hx => by
    rw [length_toBits]; split
    · omega
    · next h0 => exact (Nat.log2_lt h0).mpr hx
  have := hl hx
  have := hl hy
  rw [nat_eq x, nat_eq y]
  does [h1, h2]
  omega

/-! ## Shifting -/

theorem does_pad (n : Nat) : ∀ a : List Bool, Does wordTools 28 [.marks n, .digits a]
    (.digits (List.replicate n false ++ a)) (20 * n + 10) := by
  induction n with
  | zero => intro a; does; decide
  | succ n ih =>
    intro a
    rw [marks_succ, List.replicate_succ', List.append_assoc]
    does [ih (false :: a)]
    simp only [List.length_cons, List.length_nil]; omega

theorem does_skip (n : Nat) : ∀ a : List Bool, Does wordTools 29 [.marks n, .digits a]
    (.digits (a.drop n)) (30 * n + 10) := by
  induction n with
  | zero => intro a; does; decide
  | succ n ih =>
    intro a
    rw [marks_succ, ← List.drop_tail]
    does [does_rest' a, ih a.tail]
    omega

theorem does_double (n : Nat) : ∀ m : Nat, Does wordTools 30 [.marks n, .marks m]
    (.marks (2 * n + m)) (30 * n + 10) := by
  induction n with
  | zero => intro m; rw [Nat.mul_zero, Nat.zero_add]; does; decide
  | succ n ih =>
    intro m
    rw [show 2 * (n + 1) + m = 2 * n + (m + 2) by omega, marks_succ]
    does [ih (m + 2)]
    simp only [List.length_cons, List.length_nil]; omega

theorem does_shorter (n : Nat) : ∀ w : Nat, Does wordTools 31 [.marks n, .marks w]
    (.bool (n < w)) (30 * min n w + 20) := by
  induction n with
  | zero =>
    intro w
    cases w with
    | zero => does; decide
    | succ w => rw [marks_succ, decide_eq_true (by omega : 0 < w + 1)]; does; omega
  | succ n ih =>
    intro w
    cases w with
    | zero => rw [marks_succ, decide_eq_false (by omega : ¬ n + 1 < 0)]; does; omega
    | succ w =>
      rw [marks_succ, marks_succ, show decide (n + 1 < w + 1) = decide (n < w) by simp]
      does [ih w]; omega

/-- Shifting the digits `a` up or down by `k` places. -/
def shiftList (up : Bool) (a : List Bool) (k : Nat) : List Bool :=
  if up then List.replicate k false ++ a else a.drop k

theorem shiftList_add (up : Bool) (a : List Bool) (j k : Nat) :
    shiftList up (shiftList up a j) k = shiftList up a (j + k) := by
  cases up <;> simp [shiftList, ← List.append_assoc, List.replicate_append_replicate, Nat.add_comm]

theorem toBits_pos {k : Nat} (h : 0 < k) : toBits k = decide (k % 2 = 1) :: toBits (k / 2) := by
  rw [Digits.toBits_eq, ite_eq_right (by omega)]

/-- Shift by `n` times the number with the digits of `k`. Once `n` has reached `w`, everything that
is left shifts all digits out. -/
theorem does_shift (up : Bool) (w k : Nat) : ∀ (a : List Bool) (n : Nat), 1 ≤ n →
    ∃ r : List Bool, Does wordTools 32 [.bool up, .digits a, .digits (toBits k), .marks n, .marks w]
      (.digits r) (400 * (2 * w - n) + 40 * w + 400) ∧ (r = shiftList up a (n * k) ∨ r = [] ∧ w ≤ n * k) := by
  induction k using Nat.strongRecOn with | _ k ih => ?_
  intro a n hn
  by_cases hk : k = 0
  · subst hk
    refine ⟨a, ?_, .inl (by cases up <;> simp [shiftList])⟩
    rw [show toBits 0 = [] from rfl]
    does; omega
  rw [toBits_pos (by omega)]
  have h1 := does_shorter n w
  by_cases hw : n < w
  · obtain ⟨r, h2, h3⟩ := ih (k / 2) (by omega) (shiftList up a (n * (k % 2))) (2 * n) (by omega)
    have e : n * (k % 2) + 2 * n * (k / 2) = n * k := by
      rw [Nat.mul_comm 2 n, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
    rw [shiftList_add, e] at h3
    refine ⟨r, ?_, h3.imp id fun ⟨h4, h5⟩ => ⟨h4, by omega⟩⟩
    have h4 := does_double n 0
    have h5 := does_pad n a
    have h6 := does_skip n a
    rw [decide_eq_true hw] at h1
    rcases Nat.mod_two_eq_zero_or_one k with h7 | h7
    · rw [h7, Nat.mul_zero] at h2
      rw [show shiftList up a 0 = a by cases up <;> simp [shiftList]] at h2
      rw [decide_eq_false (by omega)]
      does [h1, h2, h4]; omega
    · rw [h7, Nat.mul_one] at h2
      rw [decide_eq_true h7]
      cases up
      · rw [show shiftList false a n = a.drop n from rfl] at h2
        does [h1, h2, h4, h6]; omega
      · rw [show shiftList true a n = List.replicate n false ++ a from rfl] at h2
        does [h1, h2, h4, h5]; omega
  · rw [decide_eq_false hw] at h1
    refine ⟨[], ?_, .inr ⟨rfl, Nat.le_trans (Nat.le_of_not_lt hw) (Nat.le_mul_of_pos_right _ (by omega))⟩⟩
    does [h1]
    omega

theorem does_shifted (up : Bool) (x y w : Nat) (hx : x < 2 ^ w) :
    Does wordTools 33 [.bool up, .nat x, .nat y, .marks w]
      (.nat (if up then (x <<< y) % 2 ^ w else x >>> y)) (1000 * w + 800) := by
  obtain ⟨r, h1, h2⟩ := does_shift up w y (toBits x) 1 (Nat.le_refl _)
  have h3 := does_low r w
  rw [Nat.one_mul] at h2
  have h4 : ofBits r % 2 ^ w = if up then (x <<< y) % 2 ^ w else x >>> y := by
    have hy : w ≤ y → 2 ^ w ∣ 2 ^ y := Nat.pow_dvd_pow 2
    have hd : x >>> y ≤ x := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    cases up
    · simp only [Bool.false_eq_true, ite_false]
      rcases h2 with rfl | ⟨rfl, h2⟩
      · rw [shiftList, ite_eq_right (by simp), ofBits_drop, ofBits_toBits, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) h2))]
        simp [ofBits]
    · simp only [ite_true]
      rcases h2 with rfl | ⟨rfl, h2⟩
      · rw [shiftList, ite_eq_left rfl, ofBits_append, ofBits_replicate, ofBits_toBits,
          List.length_replicate, Nat.zero_add, Nat.shiftLeft_eq, Nat.mul_comm]
      · rw [Nat.shiftLeft_eq, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (hy h2) (Nat.dvd_mul_left _ _))]
        simp [ofBits]
  rw [h4] at h3
  rw [nat_eq x, nat_eq y]
  does [h1, h3]
  simp only [List.length_cons, List.length_nil]
  omega

/-! ## Multiplying -/

/-- Adding two numbers whose sum is at most four times as large as a word. -/
theorem does_add_nat {w x y : Nat} (h : x + y ≤ 2 ^ (w + 2)) :
    Does wordTools 12 [.nat x, .nat y] (.nat (x + y)) (160 * w + 480) := by
  have h1 := ((((does_add x y).append treeProcedures).append fill).append wordProcedures)
  refine h1.le ?_
  have : 2 ^ (w + 3) = 2 * 2 ^ (w + 2) := Nat.pow_succ'
  have := Nat.two_pow_pos (w + 2)
  have : longest x y (x + y) ≤ w + 2 := longest_le (by omega) (by omega) (by omega)
  omega

/-- Subtracting. -/
theorem does_subtract_nat {w x y : Nat} (h : x ≤ 2 ^ (w + 2)) (hy : y ≤ x) :
    Does wordTools 13 [.nat x, .nat y] (.nat (x - y)) (160 * w + 480) := by
  have h1 := ((((does_subtract x y).append treeProcedures).append fill).append wordProcedures)
  have e : (x : Int) - y = ((x - y : Nat) : Int) := by omega
  rw [e] at h1
  refine h1.le ?_
  have : 2 ^ (w + 3) = 2 * 2 ^ (w + 2) := Nat.pow_succ'
  have := Nat.two_pow_pos (w + 2)
  have : longest x y ((x - y : Nat) : Int) ≤ w + 2 := longest_le (by omega) (by omega) (by omega)
  omega

/-- Comparing two words. -/
theorem does_less_nat {w x y : Nat} (h : x < 2 ^ w) :
    Does wordTools 15 [.nat x, .nat y] (.bool (x < y)) (50 * w + 50) := by
  have h1 := ((((does_less x y).append treeProcedures).append fill).append wordProcedures)
  simp only [Int.ofNat_lt] at h1
  refine h1.le ?_
  have : 2 ^ (w + 1) = 2 * 2 ^ w := Nat.pow_succ'
  have : shorter x y ≤ w := shorter_le (.inl (by omega))
  omega

theorem mod_step (a b c m : Nat) : (a % m * b + c) % m = (a * b + c) % m := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- One round doubles what is there and adds `x` if the next digit is 1. -/
theorem does_times (x w : Nat) (hx : x < 2 ^ w) (l : List Bool) : ∀ a : Nat, a < 2 ^ w →
    Does wordTools 34 [.nat x, .digits l, .marks w, .nat a]
      (.nat ((a * 2 ^ l.length + x * ofBits l.reverse) % 2 ^ w)) (l.length * (500 * w + 1500) + 10) := by
  induction l with
  | nil =>
    intro a ha
    simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, List.reverse_nil, ofBits, Nat.mul_zero,
      Nat.add_zero, Nat.mod_eq_of_lt ha]
    does; simp
  | cons d l ih =>
    intro a ha
    have h2 : 2 ^ (w + 2) = 4 * 2 ^ w := by rw [Nat.pow_add, Nat.mul_comm]
    have h3 := does_add_nat (w := w) (x := a) (y := a) (by omega)
    have h4 := does_add_nat (w := w) (x := a + a) (y := x * d.toNat)
      (by cases d <;> simp <;> omega)
    have h5 := does_low (toBits (a + a + x * d.toNat)) w
    rw [ofBits_toBits, ← nat_eq] at h5
    have h6 := ih ((a + a + x * d.toNat) % 2 ^ w) (Nat.mod_lt _ (Nat.two_pow_pos w))
    have e : ((a + a + x * d.toNat) % 2 ^ w * 2 ^ l.length + x * ofBits l.reverse) % 2 ^ w =
        (a * 2 ^ (d :: l).length + x * ofBits (d :: l).reverse) % 2 ^ w := by
      rw [mod_step, List.reverse_cons, ofBits_append, List.length_reverse, List.length_cons, Nat.pow_succ]
      congr 1
      simp only [ofBits, Nat.mul_zero, Nat.add_zero, Nat.add_mul, Nat.mul_add]
      rw [Nat.mul_comm (2 ^ l.length) d.toNat, ← Nat.mul_assoc x, ← Nat.mul_assoc a]; omega
    rw [e] at h6
    rw [List.length_cons, Nat.succ_mul]
    cases d with
    | false =>
      simp only [Bool.toNat_false, Nat.mul_zero] at h4 h5 h6
      have h7 : Data.nat 0 = .vec [.bool false, .bool false] := nat_eq 0
      rw [h7] at h4
      does [h3, h4, h5, h6]
      simp only [List.length_cons, List.length_nil]; omega
    | true =>
      simp only [Bool.toNat_true, Nat.mul_one] at h4 h5 h6
      does [h3, h4, h5, h6]
      omega

theorem does_product (x y w : Nat) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    Does wordTools 35 [.nat x, .nat y, .marks w] (.nat ((x * y) % 2 ^ w))
      (w * (500 * w + 1500) + 100 * w + 100) := by
  have h1 := does_keep (toBits y) w []
  have h2 := does_times x w hx ((toBits y).take w).reverse 0 (Nat.two_pow_pos w)
  rw [List.append_nil] at h1
  rw [List.reverse_reverse, ofBits_take, ofBits_toBits, Nat.zero_mul, Nat.zero_add,
    Nat.mod_eq_of_lt hy, List.length_reverse, List.length_take, nat_eq 0] at h2
  have h3 := Nat.mul_le_mul_right (500 * w + 1500) (Nat.min_le_left w (toBits y).length)
  rw [nat_eq y]
  does [h1, h2]
  simp only [List.length_cons, List.length_nil]
  omega

end BetterBound.Machines
