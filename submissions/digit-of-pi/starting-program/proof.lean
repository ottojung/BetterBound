import BetterBound.Problems.DigitOfPi
import BetterBound.Certify
import BetterBound.Library.BinaryDigits
import BetterBound.Library.DigitsOfPi

/-! # The starting program for `digit-of-pi`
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
        exact Or.inl ⟨rfl, by omega, by rw [eE]; nlinarith⟩
      · obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_lt hK0
        refine Or.inr ⟨K', by omega, ?_⟩
        push_cast at H ⊢; linarith) (by omega) (by omega)
    have main : WP program [.int left, .int step, .int sq, .int (2 * j + 3 : Nat), .int (P sq p₀ e₀ j),
        .int (Q sq q₀ j), .int (E e₀ j)] (.bind "m" (.call 1 [.var 3, .var 2])
          (.call 2 [.op .sub [.var 0, .var 1], .var 1, .var 2, .op .add [.var 3, .int 2],
            .op .sub [.call 1 [.var 7, .var 4], .var 6], .call 1 [.var 7, .var 5],
            .op .sub [.int 0, .call 1 [.var 3, .var 6]]])) ⟨h, t + 10⟩
        (Ends sq step p₀ q₀ e₀ j (K + 1) left h (2 * t + (K + 1) * each κ o u w j (K + 1) + 40)) := by
      step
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
      rw [hEach]
      omega
    by_cases hl : left < 1
    · have he : ¬ E e₀ j < 0 := fun he => hstop ⟨hl, he⟩
      refine Calls.intro rfl rfl ?_
      trace_state
      sorry
    · sorry

end Submission
