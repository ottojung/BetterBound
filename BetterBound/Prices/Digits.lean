import BetterBound.Rules
import BetterBound.Reader
/-!
# `+`, `-`, `=` and `<` without arithmetic

The language has four operations on whole numbers of any length. This file writes each of
them as a program of the language that uses no arithmetic at all: only `if`, `let*`, calls,
`#t` and `#f`, `vector`, and `vector-ref` at the places 0 and 1. A number is a chain of its
binary digits.

`replaced` says that these programs give the same answers as the built-in operations, and
that they take at most 160 times the steps (50 times for `=` and `<`), however long the
numbers are. `digits_plain` says that they use nothing else, and `exists_whole` that every
whole number can be written down this way.
-/
namespace BetterBound.Digits

def digits : Program := scheme! "
; The digits of a number 0 or more are a chain, lowest first: (vector digit rest),
; where a digit is #t for 1 and #f for 0. When no digits are left, the chain is #f.
; So 6, which is 110 in binary, is (vector #f (vector #t (vector #t #f))).

(define (digit n)
  (if n (vector-ref n 0) #f))

(define (rest n)
  (if n (vector-ref n 1) #f))

(define (differ? x y)
  (if x (if y #f #t) y))

; are the digits the same?
(define (same? a b)
  (if a
      (if b
          (if (differ? (vector-ref a 0) (vector-ref b 0))
              #f
              (same? (vector-ref a 1) (vector-ref b 1)))
          #f)
      (if b #f #t)))

; is a smaller than b? The highest place where they differ decides,
; so each round keeps the answer for the places before it
(define (smaller? a b so-far)
  (if a
      (if b
          (smaller? (vector-ref a 1) (vector-ref b 1)
                    (if (differ? (vector-ref a 0) (vector-ref b 0))
                        (vector-ref b 0)
                        so-far))
          #f)
      (if b #t so-far)))

; the digits of a result come out lowest first and pile up with the highest on top:
; leave out the 0s on top, then turn the pile round
(define (drop-zeros pile)
  (if pile
      (if (vector-ref pile 0) pile (drop-zeros (vector-ref pile 1)))
      #f))

(define (turn-round pile n)
  (if pile
      (turn-round (vector-ref pile 1) (vector (vector-ref pile 0) n))
      n))

; is there anything left to add?
(define (more? a b carry)
  (if a #t (if b #t carry)))

; a + b, as on paper: one place after another, with a carry
(define (plus a b carry pile)
  (if (more? a b carry)
      (let* ((x (digit a)) (y (digit b)))
        (plus (rest a) (rest b)
              (if (differ? x y) carry x)
              (vector (differ? (differ? x y) carry) pile)))
      (turn-round (drop-zeros pile) #f)))

; a - b, as on paper, where b is not larger than a
(define (minus a b borrow pile)
  (if a
      (let* ((x (digit a)) (y (digit b)))
        (minus (rest a) (rest b)
               (if (differ? x y) y borrow)
               (vector (differ? (differ? x y) borrow) pile)))
      (turn-round (drop-zeros pile) #f)))

; a whole number is (vector negative? digits), and 0 is not negative
(define (signed negative n)
  (vector (if n negative #f) n))

(define (add-signed s a t b)
  (if (differ? s t)
      (if (smaller? a b #f)
          (signed t (minus b a #f #f))
          (signed s (minus a b #f #f)))
      (signed s (plus a b #f #f))))

; the four operations
(define (add a b)
  (add-signed (vector-ref a 0) (vector-ref a 1) (vector-ref b 0) (vector-ref b 1)))

(define (subtract a b)
  (add-signed (vector-ref a 0) (vector-ref a 1)
              (if (vector-ref b 0) #f #t) (vector-ref b 1)))

(define (equal a b)
  (if (differ? (vector-ref a 0) (vector-ref b 0))
      #f
      (same? (vector-ref a 1) (vector-ref b 1))))

(define (less a b)
  (if (vector-ref a 0)
      (if (vector-ref b 0) (smaller? (vector-ref b 1) (vector-ref a 1) #f) #t)
      (if (vector-ref b 0) #f (smaller? (vector-ref a 1) (vector-ref b 1) #f))))"

/-! ## Chains of digits -/

theorem toBits_eq (n : Nat) : toBits n = if n = 0 then [] else decide (n % 2 = 1) :: toBits (n / 2) := by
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

/-- In the heap `H`, the value `v` is a chain of the digits `l`. -/
def Chain (H : List (List Val)) : Val → List Bool → Prop
  | v, [] => v = .bool false
  | v, b :: l => ∃ i w, v = .vec i ∧ H[i]? = some [.bool b, w] ∧ Chain H w l

/-- In the heap `H`, the value `v` is the chain of the binary digits of `n`. -/
def Num (H : List (List Val)) (v : Val) (n : Nat) : Prop := Chain H v (toBits n)

variable {H : List (List Val)} {v w : Val} {n t : Nat}

theorem num_zero : Num H v 0 ↔ v = .bool false := by
  rw [Num, toBits_eq]; simp [Chain]

theorem num_pos (h : 0 < n) : Num H v n ↔
    ∃ i w, v = .vec i ∧ H[i]? = some [.bool (n % 2 = 1), w] ∧ Num H w (n / 2) := by
  rw [Num, toBits_eq, ite_eq_right (by omega)]; rfl

theorem Chain.keep {l : List Bool} (h : Chain H v l) (H' : List (List Val)) : Chain (H ++ H') v l := by
  induction l generalizing v with
  | nil => exact h
  | cons b l ih =>
    obtain ⟨i, w, h1, h2, h3⟩ := h
    exact ⟨i, w, h1, BetterBound.keep h2 H', ih h3⟩

theorem Num.keep (h : Num H v n) (H' : List (List Val)) : Num (H ++ H') v n := Chain.keep h H'

theorem differ_iff {x y : Bool} {s : State} {Q} : Calls digits 2 [.bool x, .bool y] s Q ↔
    Q (.bool (x != y)) (s.pay (if x then 4 else 3)) := by
  constructor
  · rintro ⟨g, h1, -, h⟩
    cases h1; revert h; cases x <;> cases y <;> step <;> exact id
  · intro h
    refine Calls.intro rfl rfl ?_
    revert h; cases x <;> cases y <;> step <;> exact id

/-- `digit` gives the lowest digit, 0 when there is none. -/
theorem digit_spec (h : Num H v n) {Q : Val → State → Prop}
    (hq : ∀ t', t' ≤ t + 4 → Q (.bool (n % 2 = 1)) ⟨H, t'⟩) : Calls digits 0 [v] ⟨H, t⟩ Q := by
  by_cases h0 : n = 0
  · subst h0; rw [num_zero] at h; subst h
    enter; exact hq _ (by omega)
  · obtain ⟨i, w, rfl, h2, -⟩ := (num_pos (by omega)).mp h
    enter [h2]; exact hq _ (by omega)

/-- `rest` halves a number. -/
theorem rest_spec (h : Num H v n) {Q : Val → State → Prop}
    (hq : ∀ w t', t' ≤ t + 4 → Num H w (n / 2) → Q w ⟨H, t'⟩) : Calls digits 1 [v] ⟨H, t⟩ Q := by
  by_cases h0 : n = 0
  · subst h0; have h1 := h; rw [num_zero] at h; subst h
    enter; exact hq _ _ (by omega) h1
  · obtain ⟨i, w, rfl, h2, h3⟩ := (num_pos (by omega)).mp h
    enter [h2]; exact hq _ _ (by omega) h3

/-! ## Comparing -/

/-- `same?` stops where the shorter number ends. -/
theorem same_spec (k : Nat) : ∀ {a b t : Nat} {v w : Val}, a < 2 ^ k ∨ b < 2 ^ k →
    Num H v a → Num H w b → Calls digits 3 [v, w] ⟨H, t⟩ fun r s =>
      r = .bool (a = b) ∧ s.heap = H ∧ s.steps ≤ t + 22 * k + 4 := by
  induction k using Nat.strongRecOn with | _ k ih => ?_
  intro a b t v w hab hv hw
  by_cases ha0 : a = 0
  · subst ha0; rw [num_zero] at hv; subst hv
    by_cases hb0 : b = 0
    · subst hb0; rw [num_zero] at hw; subst hw; enter; exact ⟨by simp, by omega⟩
    · obtain ⟨j, w', rfl, -, -⟩ := (num_pos (by omega)).mp hw
      enter; exact ⟨by simp; omega, by omega⟩
  · obtain ⟨i, v', rfl, h1, h2⟩ := (num_pos (by omega)).mp hv
    by_cases hb0 : b = 0
    · subst hb0; rw [num_zero] at hw; subst hw
      enter; exact ⟨by simp; omega, by omega⟩
    · obtain ⟨j, w', rfl, h3, h4⟩ := (num_pos (by omega)).mp hw
      obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by cases k <;> simp at hab ⊢; omega⟩
      rw [Nat.pow_succ] at hab
      enter [h1, h3, differ_iff]
      have h5 : (if decide (a % 2 = 1) = true then 4 else 3) ≤ 4 := by split <;> decide
      split
      · next h =>
        have h : a % 2 = 1 ↔ b % 2 = 1 := by simpa using h
        refine (ih k (by omega) (by omega) h2 h4).mono fun r s ⟨e1, e2, e3⟩ => ⟨?_, e2, by omega⟩
        rw [e1]; congr 1; rw [decide_eq_decide]; omega
      · next h =>
        have h : ¬(a % 2 = 1 ↔ b % 2 = 1) := by simpa using h
        exact ⟨by rw [eq_comm, decide_eq_false_iff_not]; omega, by omega⟩

/-- So does `smaller?`. -/
theorem smaller_spec (k : Nat) : ∀ {a b t : Nat} {v w : Val} {r : Bool}, a < 2 ^ k ∨ b < 2 ^ k →
    Num H v a → Num H w b → Calls digits 4 [v, w, .bool r] ⟨H, t⟩ fun x s =>
      x = .bool (a < b ∨ a = b ∧ r = true) ∧ s.heap = H ∧ s.steps ≤ t + 25 * k + 5 := by
  induction k using Nat.strongRecOn with | _ k ih => ?_
  intro a b t v w r hab hv hw
  by_cases ha0 : a = 0
  · subst ha0; rw [num_zero] at hv; subst hv
    by_cases hb0 : b = 0
    · subst hb0; rw [num_zero] at hw; subst hw; enter; exact ⟨by simp, by omega⟩
    · obtain ⟨j, w', rfl, -, -⟩ := (num_pos (by omega)).mp hw
      enter; exact ⟨by simp; omega, by omega⟩
  · obtain ⟨i, v', rfl, h1, h2⟩ := (num_pos (by omega)).mp hv
    by_cases hb0 : b = 0
    · subst hb0; rw [num_zero] at hw; subst hw
      enter; exact ⟨by simp; omega, by omega⟩
    · obtain ⟨j, w', rfl, h3, h4⟩ := (num_pos (by omega)).mp hw
      obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by cases k <;> simp at hab ⊢; omega⟩
      rw [Nat.pow_succ] at hab
      enter [h1, h3, differ_iff]
      have h5 : (if decide (a % 2 = 1) = true then 4 else 3) ≤ 4 := by split <;> decide
      split
      · next h =>
        have h : a % 2 = 1 ↔ b % 2 = 1 := by simpa using h
        refine (ih k (by omega) (by omega) h2 h4).mono fun x s ⟨e1, e2, e3⟩ => ⟨?_, e2, by omega⟩
        rw [e1]; congr 1; rw [decide_eq_decide]; cases r <;> simp <;> omega
      · next h =>
        have h : ¬(a % 2 = 1 ↔ b % 2 = 1) := by simpa using h
        refine (ih k (by omega) (by omega) h2 h4).mono fun x s ⟨e1, e2, e3⟩ => ⟨?_, e2, by omega⟩
        rw [e1]; congr 1; rw [decide_eq_decide, decide_eq_true_eq]; cases r <;> simp <;> omega

/-! ## Adding and subtracting -/

/-- The number whose lowest digits are in the pile `l`, with `n` above them. -/
def under : List Bool → Nat → Nat
  | [], n => n
  | d :: l, n => under l (d.toNat + 2 * n)

/-- A new link with the digit `d` in front of `n`. -/
theorem num_cons (h : Num H w n) (d : Bool) (h0 : 0 < d.toNat + 2 * n) :
    Num (H ++ [[.bool d, w]]) (.vec H.length) (d.toNat + 2 * n) := by
  have h1 : decide ((d.toNat + 2 * n) % 2 = 1) = d := by
    cases d <;> simp <;> omega
  have h2 : (d.toNat + 2 * n) / 2 = n := by cases d <;> simp <;> omega
  rw [num_pos h0, h1, h2]
  exact ⟨_, _, rfl, get_last, h.keep _⟩

theorem turn_spec (l : List Bool) : ∀ {H : List (List Val)} {v w : Val} {n t : Nat}, Chain H v l →
    Num H w n → (n = 0 → l = [] ∨ ∃ l', l = true :: l') →
    Calls digits 6 [v, w] ⟨H, t⟩ fun x s => (∃ H', s.heap = H ++ H') ∧ Num s.heap x (under l n) ∧
      s.steps ≤ t + 13 * l.length + 3 := by
  induction l with
  | nil =>
    intro H v w n t hv hw _
    obtain rfl : v = _ := hv
    enter; exact ⟨⟨[], by simp⟩, hw, by simp⟩
  | cons d l ih =>
    intro H v w n t hv hw h0
    obtain ⟨i, v', rfl, h1, h2⟩ := hv
    have hp : 0 < d.toNat + 2 * n := by
      by_cases hn : n = 0
      · rcases h0 hn with h | ⟨l', h⟩ <;> simp at h; simp [h.1]; omega
      · omega
    enter [h1]
    refine (ih (h2.keep _) (num_cons hw d hp) (fun h => by omega)).mono ?_
    rintro x s ⟨⟨H', e1⟩, e2, e3⟩
    exact ⟨⟨_, by rw [e1, List.append_assoc]⟩, e2, by omega⟩

theorem drop_spec (l : List Bool) : ∀ {v : Val} {t : Nat}, Chain H v l →
    Calls digits 5 [v] ⟨H, t⟩ fun x s => s.heap = H ∧ (∃ l', Chain H x l' ∧
      under l' 0 = under l 0 ∧ l'.length ≤ l.length ∧ (l' = [] ∨ ∃ r, l' = true :: r)) ∧
      s.steps ≤ t + 9 * l.length + 2 := by
  induction l with
  | nil =>
    intro v t hv
    obtain rfl : v = _ := hv
    enter; exact ⟨⟨[], rfl, rfl, Nat.le_refl _, .inl rfl⟩, by simp⟩
  | cons d l ih =>
    intro v t hv
    have hv' := hv
    obtain ⟨i, v', rfl, h1, h2⟩ := hv
    cases d with
    | true => enter [h1]; exact ⟨⟨_, hv', rfl, Nat.le_refl _, .inr ⟨l, rfl⟩⟩, by omega⟩
    | false =>
      enter [h1]
      refine (ih h2).mono ?_
      rintro x s ⟨e1, ⟨l', e2, e3, e4, e5⟩, e6⟩
      exact ⟨e1, ⟨l', e2, e3, by omega, e5⟩, by omega⟩

theorem more_spec {a b : Nat} {c : Bool} (ha : Num H v a) (hb : Num H w b) {Q : Val → State → Prop}
    (hq : ∀ t', t' ≤ t + 5 → Q (.bool (0 < a + b + c.toNat)) ⟨H, t'⟩) :
    Calls digits 7 [v, w, .bool c] ⟨H, t⟩ Q := by
  by_cases ha0 : a = 0
  · subst ha0; rw [num_zero] at ha; subst ha
    by_cases hb0 : b = 0
    · subst hb0; rw [num_zero] at hb; subst hb
      enter; cases c <;> exact hq _ (by omega)
    · obtain ⟨j, w', rfl, -, -⟩ := (num_pos (by omega)).mp hb
      enter; rw [show true = decide (0 < 0 + b + c.toNat) by simp; omega]; exact hq _ (by omega)
  · obtain ⟨j, w', rfl, -, -⟩ := (num_pos (by omega)).mp ha
    enter; rw [show true = decide (0 < a + b + c.toNat) by simp; omega]; exact hq _ (by omega)

/-- The end of `plus` and `minus`: the pile becomes a number. -/
theorem finish_spec {l : List Bool} (hv : Chain H v l) :
    Calls digits 5 [v] ⟨H, t⟩ fun v s => Calls digits 6 [v, .bool false] (s.pay 1) fun x s =>
      (∃ H', s.heap = H ++ H') ∧ Num s.heap x (under l 0) ∧ s.steps ≤ t + 22 * l.length + 6 := by
  refine (drop_spec l hv).mono ?_
  rintro x ⟨_, _⟩ ⟨rfl, ⟨l', e2, e3, e4, e5⟩, e6⟩
  refine (turn_spec l' e2 (num_zero.mpr rfl) fun _ => e5).mono ?_
  rintro x s ⟨h1, h2, h3⟩
  simp only at e6 h3
  exact ⟨h1, e3 ▸ h2, by omega⟩

/-- One place of `plus`: the digit `d` goes on the pile, and `c'` is the next carry. -/
theorem plus_round {a b : Nat} {u : Val} {c : Bool} {l : List Bool}
    (hv : Num H v a) (hw : Num H w b) (hu : Chain H u l) (h0 : 0 < a + b + c.toNat)
    {Q : Val → State → Prop}
    (hq : ∀ (d c' : Bool) (H' : List (List Val)) v' w' u' t',
      d.toNat + 2 * c'.toNat = a % 2 + b % 2 + c.toNat → t' ≤ t + 60 → (∃ G, H' = H ++ G) →
      Num H' v' (a / 2) → Num H' w' (b / 2) → Chain H' u' (d :: l) →
      Calls digits 8 [v', w', .bool c', u'] ⟨H', t'⟩ Q) :
    Calls digits 8 [v, w, .bool c, u] ⟨H, t⟩ Q := by
  enter
  refine more_spec hv hw fun t1 h1 => ?_
  step
  rw [ite_eq_left (by omega)]
  refine digit_spec hv fun t2 h2 => ?_
  step
  refine digit_spec hw fun t3 h3 => ?_
  step
  refine rest_spec hv fun v' t4 h4 hv' => ?_
  step
  refine rest_spec hw fun w' t5 h5 hw' => ?_
  step [differ_iff]
  have key : ∀ (d c' : Bool) t', d.toNat + 2 * c'.toNat = a % 2 + b % 2 + c.toNat → t' ≤ t + 60 →
      Calls digits 8 [v', w', .bool c', .vec H.length] ⟨H ++ [[.bool d, u]], t'⟩ Q :=
    fun d c' t' e1 e2 => hq d c' _ v' w' _ t' e1 e2 ⟨_, rfl⟩ (hv'.keep _) (hw'.keep _)
      ⟨_, _, rfl, get_last, hu.keep _⟩
  rcases Nat.mod_two_eq_zero_or_one a with h6 | h6 <;>
    rcases Nat.mod_two_eq_zero_or_one b with h7 | h7 <;> cases c <;>
    simp [h6, h7] <;> refine key _ _ _ ?_ ?_ <;> first | omega | simp [h6, h7]

/-- `plus` with nothing left to add. -/
theorem plus_end {u : Val} {l : List Bool} (hu : Chain H u l) :
    Calls digits 8 [.bool false, .bool false, .bool false, u] ⟨H, t⟩ fun x s =>
      (∃ H', s.heap = H ++ H') ∧ Num s.heap x (under l 0) ∧ s.steps ≤ t + 22 * l.length + 18 := by
  enter
  refine more_spec (num_zero.mpr rfl) (num_zero.mpr rfl) fun t1 h1 => ?_
  step
  rw [ite_eq_right (by simp)]
  exact (finish_spec hu).mono fun x s h => h.mono fun x s ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩

theorem plus_spec (k : Nat) : ∀ {H : List (List Val)} {a b t : Nat} {v w u : Val} {c : Bool}
    {l : List Bool}, a + b + c.toNat < 2 ^ k → Num H v a → Num H w b → Chain H u l →
    Calls digits 8 [v, w, .bool c, u] ⟨H, t⟩ fun x s => (∃ H', s.heap = H ++ H') ∧
      Num s.heap x (under l (a + b + c.toNat)) ∧
      s.steps ≤ t + 82 * k + 22 * l.length + 18 := by
  induction k with
  | zero =>
    intro H a b t v w u c l ha hv hw hu
    simp only [Nat.pow_zero] at ha
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain rfl : c = false := by cases c <;> simp at ha ⊢
    rw [num_zero] at hv hw; subst hv hw
    exact (plus_end hu).mono fun x s ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩
  | succ k ih =>
    intro H a b t v w u c l ha hv hw hu
    rw [Nat.pow_succ] at ha
    by_cases h0 : 0 < a + b + c.toNat
    · refine plus_round hv hw hu h0 fun d c' H' v' w' u' t' e1 e2 e3 e4 e5 e6 => ?_
      obtain ⟨G, rfl⟩ := e3
      refine (ih (by omega) e4 e5 e6).mono ?_
      rintro x s ⟨⟨G', h1⟩, h2, h3⟩
      rw [List.length_cons] at h3
      refine ⟨⟨_, by rw [h1, List.append_assoc]⟩, ?_, by omega⟩
      rw [under] at h2
      rwa [show a + b + c.toNat = d.toNat + 2 * (a / 2 + b / 2 + c'.toNat) by omega]
    · obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      obtain rfl : c = false := by cases c <;> simp at h0 ⊢
      rw [num_zero] at hv hw; subst hv hw
      exact (plus_end hu).mono fun x s ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩

theorem minus_spec (k : Nat) : ∀ {H : List (List Val)} {a b t : Nat} {v w u : Val} {c : Bool}
    {l : List Bool}, a < 2 ^ k → b + c.toNat ≤ a → Num H v a → Num H w b → Chain H u l →
    Calls digits 9 [v, w, .bool c, u] ⟨H, t⟩ fun x s => (∃ H', s.heap = H ++ H') ∧
      Num s.heap x (under l (a - b - c.toNat)) ∧
      s.steps ≤ t + 82 * k + 22 * l.length + 9 := by
  induction k with
  | zero =>
    intro H a b t v w u c l ha hb hv hw hu
    obtain rfl : a = 0 := by simpa using ha
    rw [num_zero] at hv; subst hv
    enter
    refine (finish_spec hu).mono ?_
    rintro x s h; refine h.mono fun x s ⟨h1, h2, h3⟩ => ⟨h1, by simpa using h2, by omega⟩
  | succ k ih =>
    intro H a b t v w u c l ha hb hv hw hu
    rw [Nat.pow_succ] at ha
    by_cases h0 : a = 0
    · subst h0
      rw [num_zero] at hv; subst hv
      enter
      refine (finish_spec hu).mono ?_
      rintro x s h; refine h.mono fun x s ⟨h1, h2, h3⟩ => ⟨h1, by simpa using h2, by omega⟩
    · have hv0 := hv
      obtain ⟨i, _, rfl, -, -⟩ := (num_pos (by omega)).mp hv
      enter
      refine digit_spec hv0 fun t2 h2 => ?_
      step
      refine digit_spec hw fun t3 h3 => ?_
      step
      refine rest_spec hv0 fun v' t4 h4 hv' => ?_
      step
      refine rest_spec hw fun w' t5 h5 hw' => ?_
      step [differ_iff]
      have key : ∀ (d c' : Bool) t', a % 2 + 2 * c'.toNat = d.toNat + b % 2 + c.toNat →
          t' ≤ t + 60 →
          Calls digits 9 [v', w', .bool c', .vec H.length] ⟨H ++ [[.bool d, u]], t'⟩ fun x s =>
            (∃ H', s.heap = H ++ H') ∧ Num s.heap x (under l (a - b - c.toNat)) ∧
            s.steps ≤ t + 82 * (k + 1) + 22 * l.length + 9 := by
        intro d c' t' e1 e2
        have := d.toNat_le
        refine (ih (by omega) (by omega) (hv'.keep _) (hw'.keep _)
          (l := d :: l) ⟨_, _, rfl, get_last, hu.keep _⟩).mono ?_
        rintro x s ⟨⟨G', h1⟩, h2, h3⟩
        rw [List.length_cons] at h3
        refine ⟨⟨_, by rw [h1, List.append_assoc]⟩, ?_, by omega⟩
        rw [under] at h2
        rwa [show a - b - c.toNat = d.toNat + 2 * (a / 2 - b / 2 - c'.toNat) by omega]
      simp only [Nat.add_assoc] at key ⊢
      rcases Nat.mod_two_eq_zero_or_one a with h6 | h6 <;>
        rcases Nat.mod_two_eq_zero_or_one b with h7 | h7 <;> cases c <;>
        simp [h6, h7] <;> refine key _ _ _ ?_ ?_ <;> first | omega | simp [h6, h7]

/-! ## Whole numbers -/

/-- In the heap `H`, the value `v` stands for the whole number `z`. -/
def Whole (H : List (List Val)) (v : Val) (z : Int) : Prop :=
  ∃ i w, v = .vec i ∧ H[i]? = some [.bool (z < 0), w] ∧ Num H w z.natAbs

/-- The sign `s` and the size `n` of `z`: for 0 the sign may be either. -/
def Sign (s : Bool) (n : Nat) (z : Int) : Prop := z = if s then -(n : Int) else n

/-- More binary digits than either number has. -/
theorem lt_pow (x y z : Int) :
    x.natAbs < 2 ^ (longest x y z + 1) ∧ y.natAbs < 2 ^ (longest x y z + 1) := by
  have := Nat.lt_log2_self (n := max (max x.natAbs y.natAbs) z.natAbs)
  unfold longest; omega

/-- The same for the result, when both signs are the same. -/
theorem sum_lt {x y : Int} {a b : Nat} {s r : Bool} (hs : Sign s a x) (hr : Sign r b y) (h : s = r)
    (z : Int) : a + b < 2 ^ (longest x z (x + y) + 1) := by
  have := Nat.lt_log2_self (n := max (max x.natAbs z.natAbs) (x + y).natAbs)
  have : (x + y).natAbs = a + b := by subst h; rw [hs, hr]; cases s <;> simp <;> omega
  unfold longest; omega

theorem lt_pow_or (x y : Int) :
    x.natAbs < 2 ^ (shorter x y + 1) ∨ y.natAbs < 2 ^ (shorter x y + 1) := by
  have := Nat.lt_log2_self (n := min x.natAbs y.natAbs)
  unfold shorter; omega

theorem signed_spec {s : Bool} {z : Int} (h : Num H v n) (hs : Sign s n z) :
    Calls digits 10 [.bool s, v] ⟨H, t⟩ fun x st =>
      (∃ H', st.heap = H ++ H') ∧ Whole st.heap x z ∧ st.steps ≤ t + 8 := by
  have key : ∀ t', t' ≤ t + 8 → ∀ b, b = decide (z < 0) → (∃ H', (H ++ [[Val.bool b, v]]) = H ++ H') ∧
      Whole (H ++ [[Val.bool b, v]]) (.vec H.length) z ∧ t' ≤ t + 8 := by
    rintro t' ht _ rfl
    refine ⟨⟨_, rfl⟩, ⟨_, _, rfl, get_last, ?_⟩, ht⟩
    rw [show z.natAbs = n by rw [hs]; split <;> omega]; exact h.keep _
  by_cases h0 : n = 0
  · subst h0; have h1 := h; rw [num_zero] at h; subst h
    enter; exact key _ (by omega) _ (by rw [hs]; simp)
  · obtain ⟨i, w, rfl, h2, h3⟩ := (num_pos (by omega)).mp h
    enter; exact key _ (by omega) _ (by rw [hs]; cases s <;> simp <;> omega)

theorem addSigned_spec {a b k : Nat} {x y : Int} {s r : Bool} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (hab : s = r → a + b < 2 ^ k) (hv : Num H v a) (hw : Num H w b) (hs : Sign s a x) (hr : Sign r b y) :
    Calls digits 11 [.bool s, v, .bool r, w] ⟨H, t⟩ fun u st =>
      (∃ H', st.heap = H ++ H') ∧ Whole st.heap u (x + y) ∧ st.steps ≤ t + 107 * k + 38 := by
  enter [differ_iff]
  have h5 : (if s = true then 4 else 3) ≤ 4 := by split <;> decide
  split
  · next h =>
    obtain rfl : s = r := by simpa using h
    refine (plus_spec k (c := false) (by simpa using hab rfl) hv hw (l := []) rfl).mono ?_
    rintro u ⟨_, _⟩ ⟨⟨G, rfl⟩, h2, h3⟩
    simp only at h2 h3
    refine (signed_spec (z := x + y) h2 ?_).mono ?_
    · rw [hs, hr, Sign, under]; cases s <;> simp <;> omega
    · rintro u st ⟨⟨G', e1⟩, e2, e3⟩
      simp only [List.length_nil] at h3 e3
      exact ⟨⟨_, by rw [e1, List.append_assoc]⟩, e2, by omega⟩
  · next h =>
    have h : s ≠ r := by simpa using h
    refine (smaller_spec k (.inl ha) hv hw).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, e3⟩
    step
    simp only at e3
    split
    · next hl =>
      have hl : a < b := by simpa using hl
      refine (minus_spec k hb (c := false) (by simp; omega) hw hv (l := []) rfl).mono ?_
      rintro u ⟨_, _⟩ ⟨⟨G, rfl⟩, h2, h3⟩
      simp only at h2 h3
      refine (signed_spec (z := x + y) h2 ?_).mono ?_
      · rw [hs, hr, Sign, under]; cases s <;> cases r <;> simp at h ⊢ <;> omega
      · rintro u st ⟨⟨G', e1⟩, e2, e4⟩
        simp only [List.length_nil] at h3 e4
        exact ⟨⟨_, by rw [e1, List.append_assoc]⟩, e2, by omega⟩
    · next hl =>
      have hl : b ≤ a := by simpa using hl
      refine (minus_spec k ha (c := false) (by simpa using hl) hv hw (l := []) rfl).mono ?_
      rintro u ⟨_, _⟩ ⟨⟨G, rfl⟩, h2, h3⟩
      simp only at h2 h3
      refine (signed_spec (z := x + y) h2 ?_).mono ?_
      · rw [hs, hr, Sign, under]; cases s <;> cases r <;> simp at h ⊢ <;> omega
      · rintro u st ⟨⟨G', e1⟩, e2, e4⟩
        simp only [List.length_nil] at h3 e4
        exact ⟨⟨_, by rw [e1, List.append_assoc]⟩, e2, by omega⟩

theorem sign_abs (x : Int) : Sign (x < 0) x.natAbs x := by
  unfold Sign; split <;> simp_all <;> omega

variable {x y : Int}

theorem add_spec (hv : Whole H v x) (hw : Whole H w y) :
    Calls digits 12 [v, w] ⟨H, t⟩ fun u st => (∃ H', st.heap = H ++ H') ∧
      Whole st.heap u (x + y) ∧ st.steps ≤ t + 160 * (1 + longest x y (x + y)) := by
  obtain ⟨i, v', rfl, h1, h2⟩ := hv
  obtain ⟨j, w', rfl, h3, h4⟩ := hw
  enter [h1, h3]
  exact (addSigned_spec (lt_pow x y (x + y)).1 (lt_pow x y (x + y)).2
    (sum_lt (sign_abs x) (sign_abs y) · y) h2 h4 (sign_abs x) (sign_abs y)).mono
    fun u st ⟨e1, e2, e3⟩ => ⟨e1, e2, by omega⟩

theorem subtract_spec (hv : Whole H v x) (hw : Whole H w y) :
    Calls digits 13 [v, w] ⟨H, t⟩ fun u st => (∃ H', st.heap = H ++ H') ∧
      Whole st.heap u (x - y) ∧ st.steps ≤ t + 160 * (1 + longest x y (x - y)) := by
  obtain ⟨i, v', rfl, h1, h2⟩ := hv
  obtain ⟨j, w', rfl, h3, h4⟩ := hw
  enter [h1, h3]
  have h5 := lt_pow x y (x - y)
  have hy : ∀ b, b = decide (¬ y < 0) → Sign b y.natAbs (-y) := by
    rintro _ rfl; unfold Sign; split <;> simp_all <;> omega
  split <;> refine (addSigned_spec h5.1 h5.2 (sum_lt (sign_abs x) (hy _ (by simp_all)) · y) h2 h4
    (sign_abs x) (hy _ (by simp_all))).mono fun u st ⟨e1, e2, e3⟩ => ⟨e1, e2, by omega⟩

theorem equal_spec (hv : Whole H v x) (hw : Whole H w y) :
    Calls digits 14 [v, w] ⟨H, t⟩ fun u st => u = .bool (x = y) ∧ st.heap = H ∧
      st.steps ≤ t + 50 * (1 + shorter x y) := by
  obtain ⟨i, v', rfl, h1, h2⟩ := hv
  obtain ⟨j, w', rfl, h3, h4⟩ := hw
  enter [h1, h3, differ_iff]
  have h5 : (if decide (x < 0) = true then 4 else 3) ≤ 4 := by split <;> decide
  split
  · next h =>
    have h : x < 0 ↔ y < 0 := by simpa using h
    refine (same_spec _ (lt_pow_or x y) h2 h4).mono fun u st ⟨e1, e2, e3⟩ =>
      ⟨?_, e2, by omega⟩
    rw [e1]; congr 1; rw [decide_eq_decide]; omega
  · next h =>
    have h : ¬(x < 0 ↔ y < 0) := by simpa using h
    exact ⟨by rw [eq_comm, decide_eq_false_iff_not]; omega, by omega⟩

theorem less_spec (hv : Whole H v x) (hw : Whole H w y) :
    Calls digits 15 [v, w] ⟨H, t⟩ fun u st => u = .bool (x < y) ∧ st.heap = H ∧
      st.steps ≤ t + 50 * (1 + shorter x y) := by
  obtain ⟨i, v', rfl, h1, h2⟩ := hv
  obtain ⟨j, w', rfl, h3, h4⟩ := hw
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp only [hx, hy, decide_true, decide_false] at h1 h3 <;>
    enter [h1, h3]
  · refine (smaller_spec _ (lt_pow_or x y).symm h4 h2).mono fun u st ⟨e1, e2, e3⟩ =>
      ⟨?_, e2, by omega⟩
    rw [e1]; congr 1; rw [decide_eq_decide]; simp; omega
  · exact ⟨by simp; omega, by omega⟩
  · exact ⟨by simp; omega, by omega⟩
  · refine (smaller_spec _ (lt_pow_or x y) h2 h4).mono fun u st ⟨e1, e2, e3⟩ =>
      ⟨?_, e2, by omega⟩
    rw [e1]; congr 1; rw [decide_eq_decide]; simp; omega

/-! ## The result -/

/-- In the heap `H`, the value `v` stands for the answer `r` of an operation. -/
def Stands (H : List (List Val)) (v : Val) : Val → Prop
  | .int z => Whole H v z
  | r => v = r

/-- The procedure at position `f` does the work of the operation `o`, for all whole numbers `x`
and `y`: its answer stands for the answer of `o`, it changes no vector that was there before,
and it takes at most `C` times the steps of `o`. Reading the two inputs is left out on both sides. -/
def Replaces (f : Nat) (o : Op) (C : Nat) : Prop :=
  ∀ H t v w x y, Whole H v x → Whole H w y → ∃ r price,
    o.run [.int x, .int y] ⟨H, t⟩ = some (r, ⟨H, t + price⟩) ∧
    Calls digits f [v, w] ⟨H, t⟩ fun u s => (∃ H', s.heap = H ++ H') ∧ Stands s.heap u r ∧
      s.steps ≤ t + C * (1 + price)

theorem replaced : Replaces 12 .add 160 ∧ Replaces 13 .sub 160 ∧
    Replaces 14 .eq 50 ∧ Replaces 15 .lt 50 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro H t v w x y hv hw <;> refine ⟨_, _, rfl, ?_⟩
  · exact add_spec hv hw
  · exact subtract_spec hv hw
  · exact (equal_spec hv hw).mono fun u s ⟨h1, h2, h3⟩ => ⟨⟨[], by simp [h2]⟩, h1, h3⟩
  · exact (less_spec hv hw).mono fun u s ⟨h1, h2, h3⟩ => ⟨⟨[], by simp [h2]⟩, h1, h3⟩

/-- Every whole number can be written down this way. -/
theorem exists_whole (H : List (List Val)) (z : Int) : ∃ H' v, Whole (H ++ H') v z := by
  have h : ∀ (l : List Bool) (H : List (List Val)), ∃ H' v, Chain (H ++ H') v l := by
    intro l
    induction l with
    | nil => exact fun H => ⟨[], _, rfl⟩
    | cons b l ih =>
      intro H
      obtain ⟨H', v, h⟩ := ih H
      exact ⟨H' ++ [[.bool b, v]], _, by
        rw [← List.append_assoc]; exact ⟨_, _, rfl, get_last, h.keep _⟩⟩
  obtain ⟨H', v, h⟩ := h (toBits z.natAbs) H
  exact ⟨H' ++ [[.bool (z < 0), v]], _, by
    rw [← List.append_assoc]; exact ⟨_, _, rfl, get_last, h.keep _⟩⟩

mutual
/-- Only `if`, `let*`, calls, `#t`, `#f`, `vector`, and `vector-ref` at the places 0 and 1. -/
def plain : Expr → Bool
  | .bool _ | .var _ => true
  | .op .vector es | .call _ es => plains es
  | .op .vectorRef [e, .int 0] | .op .vectorRef [e, .int 1] => plain e
  | .ite c t e => plain c && plain t && plain e
  | .bind _ e b => plain e && plain b
  | _ => false
def plains : List Expr → Bool
  | [] => true
  | e :: es => plain e && plains es
end

theorem digits_plain : digits.all (fun p => plain p.body) = true := by decide +kernel

end BetterBound.Digits
