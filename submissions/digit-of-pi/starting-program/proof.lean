import BetterBound.Problems.DigitOfPi
import BetterBound.Certify
import BetterBound.Library.BinaryDigits
import BetterBound.Library.DigitsOfPi
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-! # The starting program for `digit-of-pi`

It adds up π = 16 arctan(1/5) - 4 arctan(1/239), John Machin's formula, as one fraction p/q that
is a little below π. Then it takes the digits of p/q one by one.

If p/q is less than 1/10^M below π, its digit at place n is the one of π, except where π · 10^n has
just passed a whole number that p/q · 10^n has not reached. Then all digits of p/q after place n
are 9, up to place M or so. So the program takes M = n + 9 first and looks at the next nine digits.
If they are all 9, it starts again with M = 45 n + 720. That is always enough, because no fraction
with n digits is that close to π (`PiDigits.pi_far`).

Nobody can rule out that second round, so it counts for every n here. It is nearly all of the
bound: the program itself takes a few thousand times fewer steps on average.
-/

set_option maxHeartbeats 1000000
open BetterBound BetterBound.Problems BetterBound.Problems.DigitOfPi

namespace Submission

def program : Program := scheme_file! "program.scm"

/-! ## Products -/

/-- What a product costs at most, where the first number has `k` binary digits and the second `w`. -/
def cost (k w : Nat) : Nat := k * (23 + 3 * k + 2 * w) + 2 * k + 12

theorem log2_le_self (k : Nat) : k.log2 ≤ k := by
  have := log2_le_line 0 k
  simpa using this

/-- What the digits from place `i` on cost each, with `k` left. -/
def lap (l w i k : Nat) : Nat := 23 + 2 * l + 2 * w + (2 * i + k)

theorem times_up (h : Heap) (w : Nat) (l : List Bool) (k i : Nat) (b sum : Int) (t : Nat)
    (hk : i + k = l.length) (hb : b.natAbs < 2 ^ (w + i)) (hs : sum.natAbs < 2 ^ (w + i)) :
    Calls program 0 [.vec h.length, .int i, .int b, .int sum] ⟨h ++ [l.map .bool], t⟩ fun v s =>
      v = .int (sum + ofBits (l.drop i) * b) ∧ s.heap = h ++ [l.map .bool] ∧
        s.steps ≤ t + k * lap l.length w i k + l.length + 8 := by
  have hlog := log2_le_self l.length
  have he : shorter i l.length ≤ l.length := Nat.le_trans (shorter_log (by omega)) hlog
  induction k generalizing i b sum t with
  | zero =>
    enter [get_last]
    simp [show i = l.length by omega, ofBits] at he ⊢; omega
  | succ k ih =>
    have hi : i < l.length := by omega
    have hp : 2 ^ (w + (i + 1)) = 2 ^ (w + i) * 2 := by rw [← Nat.add_assoc, Nat.pow_succ]
    have hq : 2 ^ (w + i + 1) = 2 ^ (w + i) * 2 := Nat.pow_succ ..
    have h1 : longest i 1 (i + 1 : Nat) ≤ l.length :=
      Nat.le_trans (longest_log (by omega) (by omega) (by omega)) hlog
    have h2 : longest b b (b + b) ≤ w + i := longest_le (by omega) (by omega) (by omega)
    have h3 : longest sum b (sum + b) ≤ w + i := longest_le (by omega) (by omega) (by omega)
    have hr : (k + 1) * lap l.length w i (k + 1) =
        k * lap l.length w (i + 1) k + (24 + 2 * l.length + 2 * w + 2 * i) := by
      simp only [lap, Nat.succ_mul, Nat.mul_add]; omega
    have hc : (l.map Val.bool)[i]? = some (.bool l[i]) := by simp [hi]
    have hd : (ofBits (l.drop i) : Int) = l[i].toNat + 2 * ofBits (l.drop (i + 1)) := by
      rw [List.drop_eq_getElem_cons hi]; simp [ofBits]
    enter [hc]
    rw [ite_eq_right (by omega), hd]
    split
    · next h =>
      exact (ih (i + 1) (b + b) sum _ (by omega) (by omega) (by omega)
        (Nat.le_trans (shorter_log (by omega)) hlog)).mono fun v s ⟨h1, h2, h3⟩ =>
          ⟨by rw [h1, h]; simp; ring, h2, by omega⟩
    · next h =>
      have h : l[i] = true := by simpa using h
      exact (ih (i + 1) (b + b) (sum + b) _ (by omega) (by omega) (by omega)
        (Nat.le_trans (shorter_log (by omega)) hlog)).mono fun v s ⟨h1, h2, h3⟩ =>
          ⟨by rw [h1, h]; simp; ring, h2, by omega⟩

/-- `times` multiplies, and leaves the vectors that are there alone. -/
theorem times {k w a : Nat} {b : Int} (ha : a < 2 ^ k) (hb : b.natAbs < 2 ^ w) (h : Heap) (t : Nat) :
    Calls program 1 [.int a, .int b] ⟨h, t⟩ fun v s =>
      v = .int (a * b) ∧ (∃ h', s.heap = h ++ h') ∧ s.steps ≤ t + cost k w := by
  have hl := length_toBits_le ha
  enter
  refine (times_up h w (toBits a) (toBits a).length 0 b 0 _ (by omega) (by simpa using hb)
    (by simp)).mono fun v s ⟨h1, h2, h3⟩ => ⟨?_, ⟨_, h2⟩, ?_⟩
  · rw [h1]; simp [ofBits_toBits]
  · have := Nat.mul_le_mul hl (show lap (toBits a).length w 0 (toBits a).length ≤
      23 + 3 * k + 2 * w by unfold lap; omega)
    unfold cost
    omega

/-! ## The sum -/

section
variable (sq p₀ q₀ : Nat) (e₀ : Int)

/-- The numbers q, e and p after `j` rounds. -/
def Q : Nat → Nat
  | 0 => q₀
  | j + 1 => (2 * j + 3) * sq * Q j
def E : Nat → Int
  | 0 => e₀
  | j + 1 => -((2 * j + 3 : Nat) * E j)
def P : Nat → Int
  | 0 => p₀
  | j + 1 => ((2 * j + 3) * sq : Nat) * P j - E e₀ j

/-- How the program's three numbers compare. -/
theorem sizes (hsq : 2 ≤ sq) (h1 : |e₀| ≤ p₀) (h2 : p₀ + |e₀| ≤ 8 * q₀) (j : Nat) :
    |E e₀ j| ≤ P sq p₀ e₀ j ∧ P sq p₀ e₀ j + |E e₀ j| ≤ 8 * Q sq q₀ j := by
  induction j with
  | zero => exact ⟨h1, h2⟩
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih
    have h3 : |E e₀ (j + 1)| = (2 * j + 3 : Nat) * |E e₀ j| := by
      rw [E, abs_neg, abs_mul]; congr 1
    have h4 : (2 * j + 3 : Nat) + 1 ≤ (2 * j + 3) * sq := by nlinarith
    have h4 : ((2 * j + 3 : Nat) : Int) + 1 ≤ ((2 * j + 3) * sq : Nat) := by exact_mod_cast h4
    have h5 := abs_nonneg (E e₀ j)
    have h6 := le_abs_self (E e₀ j)
    have h7 := neg_abs_le (E e₀ j)
    rw [h3, P, Q]
    generalize E e₀ j = e at *; generalize P sq p₀ e₀ j = p at *; generalize |e| = a at *
    push_cast at h4 ⊢
    generalize ((2 : Int) * j + 3) = o at *
    generalize (Q sq q₀ j : Int) = q at *
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left i1 (show (0 : Int) ≤ o * sq by nlinarith)]
    · nlinarith [mul_le_mul_of_nonneg_left i2 (show (0 : Int) ≤ o * sq by nlinarith)]

theorem Q_lt {κ o w : Nat} (hκ : sq < 2 ^ κ) (hw : q₀ < 2 ^ w) (j : Nat) (hj : 2 * j + 1 < 2 ^ o) :
    Q sq q₀ j < 2 ^ (w + j * (o + κ)) := by
  induction j with
  | zero => simpa [Q] using hw
  | succ j ih =>
    have h1 := ih (by omega)
    rw [Q, show w + (j + 1) * (o + κ) = o + κ + (w + j * (o + κ)) by ring, pow_add, pow_add]
    exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) hκ) h1
end

/-- What a round costs beside `(4 g + 2 o + 2) W`, where W is the number of digits of q. -/
def rest (κ o u : Nat) : Nat :=
  cost o κ + cost (o + κ) 3 + cost (o + κ) 0 + cost o 2 + 2 * (o + κ) + u + o + 60

/-- What each of the next `K` rounds takes at most, twice, from the state after `j` rounds on. -/
def each (κ o u w j K : Nat) : Nat :=
  2 * rest κ o u + 2 * ((4 * (o + κ) + 2 * o + 2) * (w + j * (o + κ))) +
    (4 * (o + κ) + 2 * o + 2) * (o + κ) * K

/-- How `add-terms` ends: after `J` rounds in all, with the sum in a new vector. -/
def Ends (sq step p₀ q₀ : Nat) (e₀ : Int) (j K : Nat) (left : Int) (h : Heap) (c : Nat) (v : Val) (s : State) :
    Prop :=
  ∃ J id, v = .vec id ∧ J ≤ j + K ∧ left ≤ ((J : Int) - j) * step ∧ E e₀ J < 0 ∧
    (∃ h', s.heap = h ++ h') ∧ s.heap[id]? = some [.int (P sq p₀ e₀ J), .int (Q sq q₀ J)] ∧
    2 * s.steps ≤ c

theorem shorter_one (a : Int) : shorter a 1 = 0 := by
  have : shorter a 1 ≤ 0 := shorter_le (Or.inr (by decide))
  omega

/-- The lengths of the numbers in a round. -/
theorem lengths {W G q q' : Nat} {p e p' e' : Int} (s1 : |e| ≤ p) (s2 : p + |e| ≤ 8 * q)
    (s3 : |e'| ≤ p') (s4 : p' + |e'| ≤ 8 * q') (hq : q < 2 ^ W) (hq' : q' < 2 ^ (W + G)) :
    p.natAbs < 2 ^ (W + 3) ∧ e.natAbs < 2 ^ (W + 2) ∧ longest (p' + e) e p' ≤ W + G + 3 ∧
      longest 0 (-e') e' ≤ W + G + 3 := by
  have a1 := abs_nonneg e
  have a2 := abs_nonneg e'
  have a3 : (e.natAbs : Int) = |e| := by simp
  have a4 : (e'.natAbs : Int) = |e'| := by simp
  have p3 : 2 ^ (W + 3) = 2 ^ W * 8 := by rw [pow_add]; rfl
  have p2 : 2 ^ (W + 2) = 2 ^ W * 4 := by rw [pow_add]; rfl
  have p4 : 2 ^ (W + G + 3 + 1) = 2 ^ (W + G) * 16 := by rw [pow_add, pow_add _ _ 3]; omega
  have p6 : 2 ^ W ≤ 2 ^ (W + G) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega, by omega, longest_le ?_ ?_ ?_, longest_le ?_ ?_ ?_⟩ <;> omega

/-- `add-terms`, from the state after `j` rounds on, takes at most `K` more. -/
theorem add_terms {sq step κ o u w p₀ q₀ : Nat} {e₀ : Int} (hsq : 2 ≤ sq) (h1 : |e₀| ≤ p₀)
    (h2 : p₀ + |e₀| ≤ 8 * q₀) (hκ : sq < 2 ^ κ) (hw : q₀ < 2 ^ w) (he0 : e₀ ≠ 0) (K : Nat) : ∀ (j : Nat)
    (left : Int) (h : Heap) (t : Nat), (K = 0 ∧ left ≤ 0 ∧ E e₀ j < 0 ∨ ∃ K', K = K' + 1 ∧ left ≤ K' * step) →
    left.natAbs + K * step < 2 ^ u → 2 * (j + K) + 3 < 2 ^ o →
    Calls program 2 [.int left, .int step, .int sq, .int (2 * j + 3 : Nat), .int (P sq p₀ e₀ j),
      .int (Q sq q₀ j), .int (E e₀ j)] ⟨h, t⟩
      (Ends sq step p₀ q₀ e₀ j K left h (2 * t + K * each κ o u w j K + 40)) := by
  -- where the loop stops
  have stop : ∀ (K j : Nat) (left : Int) (h : Heap) (t c : Nat), left < 1 → E e₀ j < 0 → 2 * t + 40 ≤ c →
      Calls program 2 [.int left, .int step, .int sq, .int (2 * j + 3 : Nat), .int (P sq p₀ e₀ j),
      .int (Q sq q₀ j), .int (E e₀ j)] ⟨h, t⟩ (Ends sq step p₀ q₀ e₀ j K left h c) := by
    intro K j left h t c hl he hc
    enter [hl, he, shorter_one]
    exact ⟨j, _, rfl, by omega, by simp; omega, he, ⟨_, rfl⟩, by simp, by simp only; omega⟩
  induction K with
  | zero =>
    intro j left h t H _ _
    obtain ⟨-, h3, h4⟩ | ⟨_, h3, _⟩ := H
    · exact stop _ _ _ _ _ _ (by omega) h4 (by omega)
    · omega
  | succ K ih =>
    intro j left h t H hu ho
    have hE (j) : E e₀ j ≠ 0 := by
      induction j with
      | zero => exact he0
      | succ j ih => rw [E]; exact neg_ne_zero.mpr (mul_ne_zero (by omega) ih)
    have H : left ≤ K * step := by
      obtain ⟨h3, -⟩ | ⟨K', h3, h4⟩ := H
      · omega
      · rwa [show K = K' by omega]
    by_cases hstop : left < 1 ∧ E e₀ j < 0
    · exact stop _ _ _ _ _ _ hstop.1 hstop.2 (by
        have := Nat.zero_le ((K + 1) * each κ o u w j (K + 1)); omega)
    have hg : 2 * j + 3 < 2 ^ o := by omega
    have hm : (2 * j + 3) * sq < 2 ^ (o + κ) := by rw [pow_add]; exact Nat.mul_lt_mul'' hg hκ
    obtain ⟨s1, s2⟩ := sizes sq p₀ q₀ e₀ hsq h1 h2 j
    obtain ⟨s3, s4⟩ := sizes sq p₀ q₀ e₀ hsq h1 h2 (j + 1)
    have hq := Q_lt sq q₀ hκ hw j (show 2 * j + 1 < 2 ^ o by omega)
    have hq' := Q_lt sq q₀ hκ hw (j + 1) (show 2 * (j + 1) + 1 < 2 ^ o by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc] at hq'
    have hK : (K + 1) * step = K * step + step := Nat.succ_mul ..
    have hEach : (K + 1) * each κ o u w j (K + 1) = K * each κ o u w (j + 1) K +
        2 * rest κ o u + 2 * ((4 * (o + κ) + 2 * o + 2) * (w + j * (o + κ))) +
          (4 * (o + κ) + 2 * o + 2) * (o + κ) := by unfold each; ring
    generalize hW : w + j * (o + κ) = W at *
    have hc : cost o κ + cost (o + κ) (W + 3) + cost (o + κ) W + cost o (W + 2) + 2 * (W + (o + κ)) + u + o + 60
        = rest κ o u + (4 * (o + κ) + 2 * o + 2) * W := by unfold rest cost; ring
    obtain ⟨bP, bE, c3, c4⟩ := lengths s1 s2 s3 s4 hq hq'
    have bQ : ((Q sq q₀ j : Nat) : Int).natAbs < 2 ^ W := by simpa using hq
    have bS : ((sq : Nat) : Int).natAbs < 2 ^ κ := by simpa using hκ
    have u1 : 2 ^ (u + 1) = 2 ^ u * 2 := Nat.pow_succ ..
    have o1 : 2 ^ (o + 1) = 2 ^ o * 2 := Nat.pow_succ ..
    have c1 : longest left step (left - step) ≤ u := longest_le (by omega) (by omega) (by omega)
    have c2 : longest (2 * j + 3 : Nat) 2 (2 * j + 5 : Nat) ≤ o :=
      longest_le (by omega) (by omega) (by omega)
    have eP : P sq p₀ e₀ (j + 1) = ((2 * j + 3 : Nat) * (sq : Int)) * P sq p₀ e₀ j - E e₀ j := by
      rw [P]; push_cast; ring
    have eQ : ((Q sq q₀ (j + 1) : Nat) : Int) = ((2 * j + 3 : Nat) * (sq : Int)) * (Q sq q₀ j : Nat) := by
      rw [Q]; push_cast; ring
    have eE : E e₀ (j + 1) = 0 - (2 * j + 3 : Nat) * E e₀ j := by rw [E]; ring
    rw [show P sq p₀ e₀ (j + 1) + E e₀ j = ((2 * j + 3 : Nat) * (sq : Int)) * P sq p₀ e₀ j by
      rw [eP]; ring, eP] at c3
    rw [show -E e₀ (j + 1) = (2 * j + 3 : Nat) * E e₀ j by rw [eE]; ring, eE] at c4
    clear s1 s2 s3 s4 hq hq' h1 h2
    have next := fun h' t' => ih (j + 1) (left - step) h' t' (by
      rcases Nat.eq_zero_or_pos K with hK0 | hK0
      · subst hK0
        have hpos : 0 < E e₀ j := by
          have := hE j; by_contra h; exact hstop ⟨by omega, by omega⟩
        have := mul_pos (show (0 : Int) < (2 * j + 3 : Nat) by omega) hpos
        exact Or.inl ⟨rfl, by omega, by rw [eE]; omega⟩
      · obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_lt hK0
        refine Or.inr ⟨K', by omega, ?_⟩
        push_cast at H ⊢; linarith) (by omega) (by omega)
    have hgo : ¬ left < 1 ∨ left < 1 ∧ ¬ E e₀ j < 0 := by omega
    rcases hgo with hl | ⟨hl, he⟩
    on_goal 1 => enter [hl, shorter_one]
    on_goal 2 => enter [hl, he, shorter_one]
    all_goals
      refine (times hg bS h _).mono ?_
      rintro _ ⟨_, t1⟩ ⟨rfl, ⟨g1, rfl⟩, b1⟩
      step
      rw [show ((2 * j + 3 : Nat) : Int) * (sq : Int) = ((2 * j + 3) * sq : Nat) by push_cast; ring] at *
      refine (times hm bP _ _).mono ?_
      rintro _ ⟨_, t2⟩ ⟨rfl, ⟨g2, rfl⟩, b2⟩
      step
      refine (times hm bQ _ _).mono ?_
      rintro _ ⟨_, t3⟩ ⟨rfl, ⟨g3, rfl⟩, b3⟩
      step
      refine (times hg bE _ _).mono ?_
      rintro _ ⟨_, t4⟩ ⟨rfl, ⟨g4, rfl⟩, b4⟩
      step
      rw [← eP, ← eQ, ← eE, show 2 * j + 5 = 2 * (j + 1) + 3 by ring]
      refine (next _ _).mono ?_
      rintro v s ⟨J, id, r1, r2, r3, r4, ⟨g5, r5⟩, r6, r7⟩
      refine ⟨J, id, r1, by omega, by push_cast at r3 ⊢; linarith, r4,
        ⟨g1 ++ (g2 ++ (g3 ++ (g4 ++ g5))), by rw [r5]; simp only [List.append_assoc]⟩, r6, ?_⟩
      simp only at b1 b2 b3 b4
      rw [← eE] at c4
      rw [hEach]
      omega

/-! ## The digits of a fraction -/

/-- What `last-digit` answers: the digit, or -1 where the next nine digits could all be 9. -/
def told (p q L : Nat) (sure : Bool) : Int :=
  if sure = true ∨ q < 1000000000 * (q - p * 10 ^ L % q) then (p * 10 ^ L / q % 10 : Nat) else -1

/-- What it costs to take q away once, and to get to the next digit. -/
def once (w : Nat) : Nat := 2 * w + 30
def next (w l : Nat) : Nat := 9 * once w + (w + cost 4 w + l + 30)

theorem last_digit {q w l : Nat} (hq0 : 0 < q) (hq : q < 2 ^ w) (sure : Bool) (f : Nat) :
    ∀ (L p count : Nat) (h : Heap) (t : Nat), 11 * L + p / q = f → count * q + p < 10 * q → L < 2 ^ l →
    Calls program 4 [.int L, .int p, .int q, .int count, .bool sure] ⟨h, t⟩ fun v s =>
      v = .int (told (count * q + p) q L sure) ∧
        s.steps ≤ t + p / q * once w + L * next w l + (4 * w + cost 30 w + 50) := by
  have hw : once w = 2 * w + 30 := rfl
  have hl : next w l = 9 * once w + (w + cost 4 w + l + 30) := rfl
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro L p count h t hf hc hL
    have w1 : 2 ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ ..
    have w4 : 2 ^ (w + 3 + 1) = 2 ^ w * 16 := by rw [pow_add, pow_add _ _ 3]; omega
    have hp : p < 10 * q := by omega
    have c1 : shorter p q ≤ w := shorter_le (by omega)
    by_cases hpq : p < q
    · have hdiv : p / q = 0 := Nat.div_eq_of_lt hpq
      cases L with
      | zero =>
        have e1 : (count * q + p) % q = p := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpq]
        have e2 : (count * q + p) / q = count := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq0, hdiv, Nat.zero_add]
        have hcount : count < 10 := by
          by_contra h; have := Nat.mul_le_mul_right q (show 10 ≤ count by omega); omega
        have e3 : told (count * q + p) q 0 sure =
            if sure = true ∨ q < 1000000000 * (q - p) then (count : Int) else -1 := by
          unfold told; rw [pow_zero, Nat.mul_one, e1, e2, Nat.mod_eq_of_lt hcount]
        rw [e3]
        have hsub : (q : Int) - p = (q - p : Nat) := by omega
        have c2 : longest q p (q - p) ≤ w := longest_le (by omega) (by omega) (by omega)
        cases sure with
        | true =>
          enter [hpq]
          simp; omega
        | false =>
          enter [hpq]
          refine (times (k := 30) (w := w) (a := 1000000000) (b := (q : Int) - p) (by norm_num) (by omega) _ _).mono ?_
          rintro _ ⟨_, t1⟩ ⟨rfl, -, b1⟩
          have c3 : shorter q ((1000000000 : Nat) * ((q : Int) - p)) ≤ w := shorter_le (by omega)
          have c5 : shorter q (1000000000 * ((q - p : Nat) : Int)) ≤ w := shorter_le (by omega)
          rw [hsub] at c3 c2 b1 ⊢
          rw [show ((1000000000 : Nat) : Int) * (q - p : Nat) = (1000000000 * (q - p) : Nat) by push_cast; rfl] at c3 ⊢
          step
          simp only at b1
          by_cases h9 : q < 1000000000 * (q - p)
          · simp [h9]; omega
          · simp [h9]; omega
      | succ L =>
        have hten : told (count * q + p) q (L + 1) sure = told (0 * q + 10 * p) q L sure := by
          unfold told
          have e1 : (count * q + p) * 10 ^ (L + 1) = (0 * q + 10 * p) * 10 ^ L + count * 10 ^ L * 10 * q := by
            rw [pow_succ]; ring
          rw [e1, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hq0, Nat.add_mul_mod_self_right]
        have hlt : 10 * p / q < 10 := (Nat.div_lt_iff_lt_mul hq0).mpr (by omega)
        have c2 : longest (L + 1 : Nat) 1 L ≤ l := by
          have : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ ..
          exact longest_le (by omega) (by omega) (by omega)
        enter [hpq]
        refine (times (k := 4) (w := w) (a := 10) (b := p) (by norm_num) (by omega) _ _).mono ?_
        rintro _ ⟨_, t1⟩ ⟨rfl, -, b1⟩
        step
        rw [show ((10 : Nat) : Int) * p = (10 * p : Nat) by push_cast; rfl, hten]
        refine (ih (11 * L + 10 * p / q) (by omega) L (10 * p) 0 _ _ rfl (by omega) (by omega)).mono
          fun v s ⟨h1, h2⟩ => ⟨h1, ?_⟩
        simp only at b1
        have h3 := Nat.mul_le_mul_right (once w) (show 10 * p / q ≤ 9 by omega)
        rw [hdiv, Nat.succ_mul]
        omega
    · have hdiv : p / q = (p - q) / q + 1 := Nat.div_eq_sub_div hq0 (by omega)
      have hcount : count < 10 := by
        by_contra h; have := Nat.mul_le_mul_right q (show 10 ≤ count by omega); omega
      have hs : (count + 1) * q = count * q + q := Nat.succ_mul ..
      have c2 : longest p q (p - q : Nat) ≤ w + 3 := longest_le (by omega) (by omega) (by omega)
      have c3 : longest count 1 (count + 1 : Nat) ≤ 3 := longest_le (by omega) (by omega) (by omega)
      enter [hpq]
      rw [show (p : Int) - q = (p - q : Nat) by omega] at *
      refine (ih (11 * L + (p - q) / q) (by omega) L (p - q) (count + 1) _ _ rfl (by omega) hL).mono
        fun v s ⟨h1, h2⟩ => ⟨by rw [h1, show (count + 1) * q + (p - q) = count * q + p by omega], ?_⟩
      rw [hdiv, Nat.succ_mul]
      omega

/-! ## How close the sum comes to π -/

/-- The first `k` terms of the series of arctan. -/
noncomputable def sums (x : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (-1) ^ i * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ))

theorem value {sq p₀ q₀ : ℕ} {e₀ : ℤ} {x c : ℝ} (hsq : 0 < sq) (hq : 0 < q₀) (hx : x ^ 2 * sq = 1)
    (he : (e₀ : ℝ) = c * x * q₀) (J : ℕ) : 0 < Q sq q₀ J ∧
      (E e₀ J : ℝ) = c * (-1) ^ J * x ^ (2 * J + 1) * Q sq q₀ J ∧
      (P sq p₀ e₀ J : ℝ) = (p₀ / q₀ - c * x + c * sums x (J + 1)) * Q sq q₀ J := by
  induction J with
  | zero =>
    have : (q₀ : ℝ) ≠ 0 := by positivity
    refine ⟨hq, by simp [E, Q, he], ?_⟩
    simp [P, Q, sums]; field_simp
  | succ J ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨Nat.mul_pos (Nat.mul_pos (by omega) hsq) i1, ?_, ?_⟩
    · rw [E, Q]; push_cast; rw [i2]
      linear_combination (-(2 * (J : ℝ) + 3) * c * (-1) ^ J * x ^ (2 * J + 1) * Q sq q₀ J) * (-hx)
    · rw [P, Q, sums, Finset.sum_range_succ, ← sums]; push_cast; rw [i2, i3]
      have h0 : (2 * ((J : ℝ) + 1) + 1) ≠ 0 := by positivity
      have h1 : (-1 : ℝ) ^ (J + 1) * (x ^ (2 * (J + 1) + 1) / (2 * ((J : ℝ) + 1) + 1)) * (2 * J + 3) =
          (-1) ^ (J + 1) * x ^ (2 * (J + 1) + 1) := by
        rw [show (2 * (J : ℝ) + 3) = 2 * ((J : ℝ) + 1) + 1 by ring]; field_simp
      linear_combination (-c * sq * Q sq q₀ J) * h1 + (c * (-1) ^ J * x ^ (2 * J + 1) * Q sq q₀ J) * hx

theorem tail {x c : ℝ} (h0 : 0 < x) (h1 : x < 1) (J : ℕ) (hc : c * (-1) ^ J < 0) :
    0 ≤ c * (Real.arctan x - sums x (J + 1)) ∧
      c * (Real.arctan x - sums x (J + 1)) ≤ |c| * x ^ (2 * J + 3) := by
  have hs : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)))
      Filter.atTop (nhds (Real.arctan x)) := by
    have := (Real.hasSum_arctan (x := x) (by rw [Real.norm_of_nonneg h0.le]; exact h1)).tendsto_sum_nat
    simpa only [mul_div_assoc] using this
  have ha : Antitone fun i : ℕ => x ^ (2 * i + 1) / (2 * i + 1 : ℕ) := by
    refine antitone_nat_of_succ_le fun i => ?_
    have := pow_le_pow_of_le_one h0.le h1.le (show 2 * i + 1 ≤ 2 * (i + 1) + 1 by omega)
    gcongr
    omega
  have hterm : ∀ i : ℕ, x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤ x ^ (2 * i + 1) := fun i =>
    div_le_self (by positivity) (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have hnext : sums x (J + 2) = sums x (J + 1) + (-1) ^ (J + 1) * (x ^ (2 * (J + 1) + 1) / (2 * (J + 1) + 1 : ℕ)) :=
    Finset.sum_range_succ _ _
  have ht := hterm (J + 1)
  have ht0 : 0 ≤ x ^ (2 * (J + 1) + 1) / ((2 * (J + 1) + 1 : ℕ) : ℝ) := by positivity
  rw [show 2 * J + 3 = 2 * (J + 1) + 1 by ring]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' J
  · have hc : c < 0 := by simpa [pow_mul] using hc
    have b1 := ha.tendsto_le_alternating_series hs k
    have b2 := ha.alternating_series_le_tendsto hs (k + 1)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring] at b2
    change _ ≤ sums x (2 * k + 1) at b1
    change sums x (2 * k + 2) ≤ _ at b2
    rw [hnext, show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num] at b2
    rw [abs_of_neg hc]
    constructor <;> nlinarith
  · have hc : 0 < c := by
      rw [pow_succ, pow_mul] at hc; norm_num at hc; exact hc
    have b1 := ha.alternating_series_le_tendsto hs (k + 1)
    have b2 := ha.tendsto_le_alternating_series hs (k + 1)
    change sums x (2 * k + 1 + 1) ≤ _ at b1
    change _ ≤ sums x (2 * k + 1 + 2) at b2
    rw [hnext, show (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 by rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num] at b2
    rw [abs_of_pos hc]
    constructor <;> nlinarith

/-- A power of a root is as small as the power it comes from says. -/
theorem small {x : ℝ} {sq a M J : ℕ} (h0 : 0 < x) (hx : x ^ 2 * sq = 1) (ha : 10 ^ a ≤ sq ^ 3)
    (hJ : 3 * M ≤ J * a) : x ^ (2 * J + 3) ≤ x ^ 3 * (1 / 10 ^ M) := by
  have h1 : (10 ^ M) ^ 3 ≤ (sq ^ J) ^ 3 := by
    calc (10 ^ M) ^ 3 = 10 ^ (3 * M) := by rw [← pow_mul, mul_comm]
      _ ≤ 10 ^ (J * a) := Nat.pow_le_pow_right (by norm_num) hJ
      _ = (10 ^ a) ^ J := by rw [← pow_mul, mul_comm]
      _ ≤ (sq ^ 3) ^ J := Nat.pow_le_pow_left ha J
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h2 : (10 : ℝ) ^ M ≤ (sq : ℝ) ^ J := by
    exact_mod_cast (Nat.pow_le_pow_iff_left (by norm_num : (3 : ℕ) ≠ 0)).mp h1
  have h3 : x ^ (2 * J) * (sq : ℝ) ^ J = 1 := by rw [pow_mul, ← mul_pow, hx, one_pow]
  have h4 : x ^ (2 * J) ≤ 1 / 10 ^ M := by
    rw [le_div_iff₀ (by positivity), ← h3]; gcongr
  rw [pow_add, mul_comm]; gcongr

/-- Where the fraction is close enough to π and its digits are not all 9, they are those of π. -/
theorem settled {n p q M : ℕ} (hq : 0 < q) (h0 : (p : ℝ) / q ≤ Real.pi) (h1 : Real.pi - p / q < 1 / 10 ^ M)
    (h : M = 45 * n + 720 ∨ n + 9 ≤ M ∧ q < 1000000000 * (q - p * 10 ^ n % q)) :
    digit n = p * 10 ^ n / q % 10 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : (0 : ℝ) < 10 ^ n := by positivity
  have hdm : p * 10 ^ n = q * (p * 10 ^ n / q) + p * 10 ^ n % q := (Nat.div_add_mod _ _).symm
  have hr : p * 10 ^ n % q < q := Nat.mod_lt _ hq
  rw [digit]
  congr 1
  rw [Nat.floor_eq_iff (by positivity)]
  generalize p * 10 ^ n / q = F at *
  generalize p * 10 ^ n % q = r at *
  have hdm' : (p : ℝ) * 10 ^ n = q * F + r := by exact_mod_cast hdm
  have hval : (p : ℝ) / q * 10 ^ n = F + r / q := by field_simp; linarith
  have hr0 : (0 : ℝ) ≤ r / q := by positivity
  have hr1 : (r : ℝ) / q < 1 := by rw [div_lt_one hq']; exact_mod_cast hr
  have hlow := mul_le_mul_of_nonneg_right h0 ht.le
  refine ⟨by linarith, ?_⟩
  rcases h with hM | ⟨hM, h9⟩
  · have hfar : 1 / (10 : ℝ) ^ M < |Real.pi - (F + 1 : ℕ) / 10 ^ n| :=
      PiDigits.pi_far hM (F + 1)
    clear hM
    by_contra hcon
    push Not at hcon
    have e1 : ((F + 1 : ℕ) : ℝ) / 10 ^ n ≤ Real.pi := by
      rw [div_le_iff₀ ht]; push_cast; exact hcon
    have e2 : (p : ℝ) / q ≤ ((F + 1 : ℕ) : ℝ) / 10 ^ n := by
      rw [le_div_iff₀ ht, hval]; push_cast; linarith
    rw [abs_of_nonneg (by linarith)] at hfar
    linarith
  · have e1 : (q : ℝ) < 1000000000 * (q - r) := by
      have : ((q - r : ℕ) : ℝ) = q - r := Nat.cast_sub hr.le
      rw [← this]; exact_mod_cast h9
    have e2 : 1 / 1000000000 < 1 - (r : ℝ) / q := by
      rw [show 1 - (r : ℝ) / q = (q - r) / q by field_simp, div_lt_div_iff₀ (by norm_num) hq']; linarith
    have e3 : 1 / (10 : ℝ) ^ M * 10 ^ n ≤ 1 / 1000000000 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
      calc (10 : ℝ) ^ n * 1000000000 = 10 ^ (n + 9) := by rw [pow_add]; norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hM
    have e4 := mul_lt_mul_of_pos_right h1 ht
    rw [sub_mul, hval] at e4
    linarith

/-! ## The whole program -/

/-- How many binary digits the denominators have after `K` rounds with 1/5, and after `K'` more
with 1/239. -/
def wide (o K : Nat) : Nat := 3 + K * (o + 5)
def wider (o K K' : Nat) : Nat := wide o K + 8 + K' * (o + 16)

/-- What `below-pi` costs, twice. -/
def sumCost (o u K K' : Nat) : Nat :=
  K * each 5 o u 3 0 K + K' * each 16 o u (wide o K + 8) 0 K' +
    2 * (cost 3 (wide o K) + 2 * cost 8 (wide o K + 3) + 2 * (wide o K + 11)) + 200

/-- `below-pi` finds a fraction less than 1/10^M below π. -/
theorem below_pi {M K K' o u : Nat} (h1 : 3 * M ≤ K * 4) (h2 : 3 * M ≤ K' * 14)
    (u1 : 3 * M + (K + 1) * 4 < 2 ^ u) (u2 : 3 * M + (K' + 1) * 14 < 2 ^ u)
    (o1 : 2 * (0 + (K + 1)) + 3 < 2 ^ o) (o2 : 2 * (0 + (K' + 1)) + 3 < 2 ^ o) (h : Heap) (t : Nat) :
    Calls program 3 [.int (3 * M : Nat)] ⟨h, t⟩ fun v s => ∃ id p q : Nat, v = .vec id ∧
      s.heap[id]? = some [.int p, .int q] ∧ 0 < q ∧ q < 2 ^ wider o (K + 1) (K' + 1) ∧
        (p : ℝ) / q ≤ Real.pi ∧ Real.pi - p / q < 1 / 10 ^ M ∧
          2 * s.steps ≤ 2 * t + sumCost o u (K + 1) (K' + 1) := by
  have hpi := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hpi3 := Real.pi_gt_three
  have ht0 : (0 : ℝ) < 1 / 10 ^ M := by positivity
  have ht1 : 1 / (10 : ℝ) ^ M ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  enter
  -- 16 arctan(1/5)
  refine (add_terms (sq := 25) (step := 4) (κ := 5) (o := o) (u := u) (w := 3) (p₀ := 16) (q₀ := 5)
    (e₀ := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (K + 1) 0
    (3 * M : Nat) h _ (Or.inr ⟨K, rfl, by exact_mod_cast h1⟩) (by rw [Int.natAbs_natCast]; exact u1) o1).mono ?_
  rintro _ ⟨_, t1⟩ ⟨J, id, rfl, hJ, hJs, hJe, ⟨g1, rfl⟩, hid, b1⟩
  obtain ⟨v1, v2, v3⟩ := value (sq := 25) (p₀ := 16) (q₀ := 5) (e₀ := 16) (x := 5⁻¹) (c := 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) J
  obtain ⟨z1, z2⟩ := sizes 25 16 5 16 (by norm_num) (by norm_num) (by norm_num) J
  have hQ := Q_lt 25 5 (κ := 5) (o := o) (w := 3) (by norm_num) (by norm_num) J (by omega)
  have hQw : 2 ^ (3 + J * (o + 5)) ≤ 2 ^ wide o (K + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  obtain ⟨p1, hp1⟩ := Int.eq_ofNat_of_zero_le ((abs_nonneg _).trans z1)
  rw [hp1] at hid v3 z1 z2
  have he1 : (16 : ℝ) * (-1) ^ J < 0 := by
    have h3 : (E 16 J : ℝ) < 0 := by exact_mod_cast hJe
    rw [v2] at h3
    have h4 : (0 : ℝ) < 5⁻¹ ^ (2 * J + 1) * Q 25 5 J := by positivity
    by_contra h5; push Not at h5
    have := mul_nonneg h5 h4.le
    linarith
  obtain ⟨r1, r2⟩ := tail (x := 5⁻¹) (c := 16) (by norm_num) (by norm_num) J he1
  have r3 := small (x := 5⁻¹) (sq := 25) (a := 4) (M := M) (J := J) (by norm_num) (by norm_num)
    (by norm_num) (by push_cast at hJs; omega)
  generalize Q 25 5 J = q1 at *
  have hq1 : (0 : ℝ) < q1 := by exact_mod_cast v1
  have v4 : (p1 : ℝ) / q1 = 16 * sums 5⁻¹ (J + 1) := by
    rw [div_eq_iff hq1.ne']; push_cast at v3; rw [v3]; ring
  rw [abs_of_pos (by norm_num)] at r2
  have r4 : (16 : ℝ) * Real.arctan 5⁻¹ - p1 / q1 ≤ 16 / 125 * (1 / 10 ^ M) := by
    rw [v4]; norm_num at r2 r3 ⊢; linarith
  have r5 : (0 : ℝ) ≤ 16 * Real.arctan 5⁻¹ - p1 / q1 := by rw [v4]; linarith
  have hmid : 0 ≤ Real.arctan 239⁻¹ := Real.arctan_nonneg.mpr (by norm_num)
  have hpq : q1 ≤ p1 := by
    have : (1 : ℝ) ≤ p1 / q1 := by linarith
    rw [le_div_iff₀ hq1, one_mul] at this
    exact_mod_cast this
  have hbq : q1 < 2 ^ wide o (K + 1) := by omega
  have hbp : ((p1 : Nat) : Int).natAbs < 2 ^ (wide o (K + 1) + 3) := by
    have := abs_nonneg (E 16 J)
    rw [pow_add]; omega
  clear v2 v3 z1 hQ hQw he1 hJe r1 r2 r3 hp1
  -- 4 arctan(1/239)
  have hid : (h ++ g1)[id]? = some [.int p1, .int q1] := hid
  simp only at b1
  step [hid]
  generalize hwide : wide o (K + 1) = W at *
  have w2 : 2 ^ (W + 3) = 2 ^ W * 8 := by rw [pow_add]; rfl
  have w3 : 2 ^ (W + 8) = 2 ^ W * 256 := by rw [pow_add]; rfl
  have w4 : 2 ^ (W + 10 + 1) = 2 ^ W * 2048 := by rw [pow_add, pow_add]; omega
  have hp8 : (p1 : Int) ≤ 8 * q1 := by have := abs_nonneg (E 16 J); omega
  refine (times (k := 3) (w := W) (a := 4) (b := q1) (by norm_num) (by omega) _ _).mono ?_
  rintro _ ⟨_, t2⟩ ⟨rfl, ⟨g2, rfl⟩, b2⟩
  step [keep hid g2]
  refine (times (k := 8) (w := W + 3) (a := 239) (b := p1) (by norm_num) hbp _ _).mono ?_
  rintro _ ⟨_, t3⟩ ⟨rfl, ⟨g3, rfl⟩, b3⟩
  step
  refine (times (k := 8) (w := W + 3) (a := 239) (b := q1) (by norm_num) (by omega) _ _).mono ?_
  rintro _ ⟨_, t4⟩ ⟨rfl, ⟨g4, rfl⟩, b4⟩
  step
  have c1 : longest 0 ((4 : Nat) * (q1 : Int)) (0 - (4 : Nat) * (q1 : Int)) ≤ W + 10 :=
    longest_le (by omega) (by omega) (by omega)
  have c2 : longest ((239 : Nat) * (p1 : Int)) (0 - (4 : Nat) * (q1 : Int))
      ((239 : Nat) * (p1 : Int) + (0 - (4 : Nat) * (q1 : Int))) ≤ W + 10 :=
    longest_le (by omega) (by omega) (by omega)
  obtain ⟨p0, hp0⟩ : ∃ p0 : Nat, (p0 : Int) = (239 : Nat) * (p1 : Int) + (0 - (4 : Nat) * (q1 : Int)) :=
    ⟨239 * p1 - 4 * q1, by omega⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : Int, e0 = 0 - (4 : Nat) * (q1 : Int) := ⟨_, rfl⟩
  have hea : |e0| = 4 * q1 := by rw [he0, abs_of_nonpos (by omega)]; push_cast; ring
  have c1' := c1
  have c2' := c2
  rw [← hp0, ← he0] at c2
  rw [← he0] at c1 hp0
  rw [← he0, ← hp0, show ((239 : Nat) : Int) * (q1 : Int) = (239 * q1 : Nat) by push_cast; ring]
  refine (add_terms (sq := 57121) (step := 14) (κ := 16) (o := o) (u := u) (w := W + 8) (p₀ := p0)
    (q₀ := 239 * q1) (e₀ := e0) (by norm_num) (by omega) (by omega) (by norm_num) (by omega) (by omega)
    (K' + 1) 0 (3 * M : Nat) _ _ (Or.inr ⟨K', rfl, by exact_mod_cast h2⟩)
    (by rw [Int.natAbs_natCast]; exact u2) o2).mono ?_
  rintro _ ⟨_, t5⟩ ⟨J', id', rfl, hJ', hJs', hJe', ⟨g5, rfl⟩, hid', b5⟩
  have her : (e0 : ℝ) = -4 * 239⁻¹ * (239 * q1 : ℕ) := by rw [he0]; push_cast; ring
  have hpr : (p0 : ℝ) = 239 * p1 - 4 * q1 := by
    have : (p0 : ℤ) = 239 * p1 - 4 * q1 := by rw [hp0, he0]; push_cast; ring
    exact_mod_cast this
  obtain ⟨v1', v2', v3'⟩ := value (sq := 57121) (p₀ := p0) (q₀ := 239 * q1) (e₀ := e0) (x := 239⁻¹)
    (c := -4) (by norm_num) (by omega) (by norm_num) her J'
  obtain ⟨z1', -⟩ := sizes 57121 p0 (239 * q1) e0 (by norm_num) (by omega) (by omega) J'
  have hQ' := Q_lt 57121 (239 * q1) (κ := 16) (o := o) (w := W + 8) (by norm_num) (by omega) J' (by omega)
  have hQw' : 2 ^ (W + 8 + J' * (o + 16)) ≤ 2 ^ wider o (K + 1) (K' + 1) := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [wider, hwide]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  obtain ⟨p2, hp2⟩ := Int.eq_ofNat_of_zero_le ((abs_nonneg _).trans z1')
  rw [hp2] at hid' v3'
  have he1' : (-4 : ℝ) * (-1) ^ J' < 0 := by
    have h3 : (E e0 J' : ℝ) < 0 := by exact_mod_cast hJe'
    rw [v2'] at h3
    have h4 : (0 : ℝ) < 239⁻¹ ^ (2 * J' + 1) * Q 57121 (239 * q1) J' := by positivity
    by_contra h5; push Not at h5
    have := mul_nonneg h5 h4.le
    linarith
  obtain ⟨r1', r2'⟩ := tail (x := 239⁻¹) (c := -4) (by norm_num) (by norm_num) J' he1'
  have r3' := small (x := 239⁻¹) (sq := 57121) (a := 14) (M := M) (J := J') (by norm_num) (by norm_num)
    (by norm_num) (by push_cast at hJs'; omega)
  generalize Q 57121 (239 * q1) J' = q2 at *
  have hq2 : (0 : ℝ) < q2 := by exact_mod_cast v1'
  have v4' : (p2 : ℝ) / q2 = p1 / q1 - 4 * sums 239⁻¹ (J' + 1) := by
    rw [div_eq_iff hq2.ne']; push_cast at v3'; rw [v3', hpr]; field_simp; ring
  rw [show |(-4 : ℝ)| = 4 by norm_num] at r2'
  refine ⟨id', p2, q2, rfl, hid', v1', by omega, ?_, ?_, ?_⟩
  · rw [v4']; linarith
  · have r3'' : (239⁻¹ : ℝ) ^ (2 * J' + 3) ≤ 1 / 1000 * (1 / 10 ^ M) :=
      r3'.trans (mul_le_mul_of_nonneg_right (by norm_num) ht0.le)
    rw [v4']; linarith
  · simp only at b2 b3 b4 b5
    unfold sumCost
    rw [hwide]
    show 2 * t5 ≤ _
    omega

/-- What `try` costs, twice. -/
def tryCost (n o u l K K' : Nat) : Nat :=
  sumCost o u K K' + 2 * (3 * once (wider o K K') + n * next (wider o K K') l +
    (4 * wider o K K' + cost 30 (wider o K K') + 50) + 30)

/-- `try` answers with the digit, or below zero where it is not sure. -/
theorem try_spec {n M K K' o u l : Nat} (h1 : 3 * M ≤ K * 4) (h2 : 3 * M ≤ K' * 14)
    (u1 : 3 * M + (K + 1) * 4 < 2 ^ u) (u2 : 3 * M + (K' + 1) * 14 < 2 ^ u)
    (o1 : 2 * (0 + (K + 1)) + 3 < 2 ^ o) (o2 : 2 * (0 + (K' + 1)) + 3 < 2 ^ o) (hn : n < 2 ^ l)
    (sure : Bool) (hM : sure = true ∧ M = 45 * n + 720 ∨ sure = false ∧ n + 9 ≤ M) (h : Heap) (t : Nat) :
    Calls program 5 [.int n, .int (3 * M : Nat), .bool sure] ⟨h, t⟩ fun v s =>
      (v = .int (digit n) ∨ sure = false ∧ v = .int (-1)) ∧
        2 * s.steps ≤ 2 * t + tryCost n o u l (K + 1) (K' + 1) := by
  enter
  refine (below_pi h1 h2 u1 u2 o1 o2 h _).mono ?_
  rintro _ ⟨h', t1⟩ ⟨id, p, q, rfl, hid, hq0, hq, h3, h4, b1⟩
  have hid : h'[id]? = some [.int p, .int q] := hid
  step [hid]
  have hlt : p / q ≤ 3 := by
    have h5 : (p : ℝ) / q < 4 := by linarith [Real.pi_lt_four]
    rw [div_lt_iff₀ (by exact_mod_cast hq0)] at h5
    have h5 : p < 4 * q := by exact_mod_cast h5
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq0).mpr h5)
  have h4q : 0 * q + p < 10 * q := by
    have := Nat.lt_mul_div_succ p hq0
    have := Nat.mul_le_mul_left q (show p / q + 1 ≤ 4 by omega)
    omega
  refine (last_digit hq0 hq sure _ n p 0 _ _ rfl h4q hn).mono fun v s ⟨h5, h6⟩ => ⟨?_, ?_⟩
  · rw [h5, Nat.zero_mul, Nat.zero_add]
    unfold told
    rcases hM with ⟨rfl, hM⟩ | ⟨rfl, hM⟩
    · rw [ite_eq_left (Or.inl rfl), settled hq0 h3 h4 (Or.inl hM)]; exact Or.inl rfl
    · split
      · next h9 =>
        rw [settled hq0 h3 h4 (Or.inr ⟨hM, h9.resolve_left (by decide)⟩)]; exact Or.inl rfl
      · exact Or.inr ⟨rfl, rfl⟩
  · have := Nat.mul_le_mul_right (once (wider o (K + 1) (K' + 1))) hlt
    simp only at b1
    unfold tryCost
    omega

/-- The program's bound, twice, where `L` is the number of binary digits of 68 n + 1200 after its
first. -/
def total (n L : Nat) : Nat :=
  tryCost n (L + 1) (L + 4) (L + 1) (n + 8) (n + 3) +
    tryCost n (L + 1) (L + 4) (L + 1) (34 * n + 541) (10 * n + 156) +
    2 * (cost 2 (L + 1) + cost 8 (L + 1) + 4 * L + 200)

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : program.Answers (args n) fun d k =>
    Correct n d ∧ 2 * k ≤ total n (68 * n + 1200).log2 := by
  have hL : 68 * n + 1200 < 2 ^ ((68 * n + 1200).log2 + 1) := Nat.lt_log2_self
  unfold total
  generalize (68 * n + 1200).log2 = L at *
  have hL4 : 2 ^ (L + 4) = 2 ^ (L + 1) * 8 := by rw [show L + 4 = L + 1 + 3 by ring, pow_add _ _ 3]; rfl
  have hL3 : 2 ^ (L + 3 + 1) = 2 ^ (L + 1) * 8 := hL4
  have hL2 : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) * 2 := Nat.pow_succ ..
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  refine (times (k := 2) (w := L + 1) (a := 3) (b := n) (by norm_num) (by omega) _ _).mono ?_
  rintro _ ⟨_, t1⟩ ⟨rfl, ⟨g1, rfl⟩, b1⟩
  step
  have c1 : longest 27 ((3 : Nat) * (n : Int)) (27 + (3 : Nat) * (n : Int)) ≤ L + 1 :=
    longest_le (by omega) (by omega) (by omega)
  have e1 : (27 + (3 : Nat) * (n : Int) : Int) = (3 * (n + 9) : Nat) := by push_cast; ring
  rw [e1] at c1 ⊢
  refine (try_spec (n := n) (M := n + 9) (K := n + 7) (K' := n + 2) (o := L + 1) (u := L + 4) (l := L + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) false
    (Or.inr ⟨rfl, by omega⟩) _ _).mono ?_
  rintro v ⟨h2, t2⟩ ⟨hv, b2⟩
  replace b2 : 2 * t2 ≤ _ + tryCost n (L + 1) (L + 4) (L + 1) (n + 8) (n + 3) := b2
  simp only at b1
  rcases hv with rfl | ⟨-, rfl⟩
  · have h0 : ¬ ((digit n : Nat) : Int) < 0 := by omega
    step [h0]
    exact ⟨.int (digit n), rfl, rfl, by omega⟩
  · step [show (-1 : Int) < 0 by decide]
    refine (times (k := 8) (w := L + 1) (a := 135) (b := n) (by norm_num) (by omega) _ _).mono ?_
    rintro _ ⟨_, t3⟩ ⟨rfl, ⟨g3, rfl⟩, b3⟩
    step
    have c2 : longest 2160 ((135 : Nat) * (n : Int)) (2160 + (135 : Nat) * (n : Int)) ≤ L + 3 :=
      longest_le (by omega) (by omega) (by omega)
    have e2 : (2160 + (135 : Nat) * (n : Int) : Int) = (3 * (45 * n + 720) : Nat) := by push_cast; ring
    rw [e2] at c2 ⊢
    obtain ⟨M, hM⟩ : ∃ M, M = 45 * n + 720 := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = 34 * n + 540 := ⟨_, rfl⟩
    obtain ⟨K', hK'⟩ : ∃ K', K' = 10 * n + 155 := ⟨_, rfl⟩
    rw [← hM] at c2 ⊢
    refine (try_spec (n := n) (M := M) (K := K) (K' := K') (o := L + 1) (u := L + 4) (l := L + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) true
      (Or.inl ⟨rfl, hM⟩) _ _).mono ?_
    rintro v ⟨h4, t4⟩ ⟨hv, b4⟩
    rw [show K + 1 = 34 * n + 541 by omega, show K' + 1 = 10 * n + 156 by omega] at b4
    simp only at b3 b4
    obtain rfl : v = .int (digit n) := by simpa using hv
    exact ⟨.int (digit n), rfl, rfl, by simp only; omega⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- The bound as polynomials in n, one for each power of the logarithm. -/
def powers : List (List ℕ) := [[155139908, 19814890, 634062], [41733770, 5288692, 167762], [2932572, 369384, 11640]]

theorem bound (n L : ℕ) : total n L = Lists.logsAt powers n L := by
  simp only [total, tryCost, sumCost, once, next, wider, wide, each, rest, cost, powers, Lists.logsAt, Lists.polyAt]
  ring

/-- The program takes at most 7,297,209,926,007 steps on average. -/
theorem certificate : Certified problem program 7297209926007 1 :=
  sizedBy.certify_logs 2 powers 68 1200 17
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d k ⟨h1, h2⟩ => ⟨h1, h2.trans_eq (bound x _)⟩)
    (by decide +kernel)

end Submission
