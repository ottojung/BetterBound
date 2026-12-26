import BetterBound.Reader
import BetterBound.Problems.ErdosStraus.Pairs

/-!
# The judge for `erdos-straus`

An input can have several right answers. This program takes n and an answer, and says whether
it is right. It multiplies and divides with binary digits, so it is fast for the large numbers
that right answers hold. The answer `(vector)` is right only if there is no sum, and then the
judge has to search. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.ErdosStraus

/-- The judge. -/
def judge : Program := scheme! "
; total doubled once for each of the first i digits, plus y wherever a digit is #t
(define (multiply-digits digits i y total)
  (if (= i 0)
      total
      (multiply-digits digits (- i 1) y
        (if (vector-ref digits (- i 1))
            (+ (+ total total) y)
            (+ total total)))))

(define (multiply x y)
  (let* ((digits (number->vector x)))
    (multiply-digits digits (vector-length digits) y 0)))

; long division by d, one digit after another, the highest first
(define (divide-digits digits i d count rest)
  (if (= i 0)
      (vector count rest)
      (let* ((next (if (vector-ref digits (- i 1))
                       (+ (+ rest rest) 1)
                       (+ rest rest))))
        (if (< next d)
            (divide-digits digits (- i 1) d (+ count count) next)
            (divide-digits digits (- i 1) d (+ (+ count count) 1) (- next d))))))

; how often d fits into x, and the rest
(define (divide x d)
  (let* ((digits (number->vector x)))
    (divide-digits digits (vector-length digits) d 0 0)))

; is 1/b + 1/c = p/q for some b and c? For each b, c is num/den, where num = q * b
; and den = p * b - q. Only b with den up to most are tried
(define (pair? p q num den most)
  (if (< most den)
      #f
      (if (= (vector-ref (divide num den) 1) 0)
          #t
          (pair? p q (+ num q) (+ den p) most))))

; the same, from the first b with den above 0
(define (any-pair? p q most)
  (let* ((parts (divide q p))
         (b (+ (vector-ref parts 0) 1)))
    (pair? p q (multiply q b) (- p (vector-ref parts 1)) most)))

; is 4/n = 1/a + 1/b + 1/c for some b and c, for this a, up to n, or a later one?
; What is left of 4/n after 1/a is p/q, where p = 4 * a - n and q = n * a
(define (any-sum? n a p q most)
  (if (< n a)
      #f
      (if (if (< 0 p) (any-pair? p q most) #f)
          #t
          (any-sum? n (+ a 1) (+ p 4) (+ q n) most))))

; is 4 * a * b * c = n * (b * c + a * c + a * b)?
(define (sum? n a b c)
  (if (< 0 a)
      (if (< 0 b)
          (if (< 0 c)
              (let* ((ab (multiply a b)))
                (= (multiply 4 (multiply ab c))
                   (multiply n (+ (multiply (+ a b) c) ab))))
              #f)
          #f)
      #f))

; #t if the answer is right for n. There is hardly ever no sum, and a short search
; almost always finds one
(define (right? n answer)
  (if (= (vector-length answer) 3)
      (sum? n (vector-ref answer 0) (vector-ref answer 1) (vector-ref answer 2))
      (if (= (vector-length answer) 0)
          (if (any-sum? n 1 (- 4 n) n 1000)
              #f
              (if (any-sum? n 1 (- 4 n) n (multiply n n))
                  #f
                  #t))
          #f)))"

/-! ## Binary digits -/

/-- Digit `i` of `x`, and nothing is left after the last one. -/
theorem go_spec : ∀ fuel x, x ≤ fuel →
    (∀ i, i < (toBits.go fuel x).length → (toBits.go fuel x)[i]? = some (decide (x / 2 ^ i % 2 = 1))) ∧
      x / 2 ^ (toBits.go fuel x).length = 0
  | 0, x, h => by
    have : x = 0 := by omega
    subst this; simp [toBits.go]
  | fuel + 1, x, h => by
    by_cases h0 : x = 0
    · subst h0; simp [toBits.go]
    · obtain ⟨h1, h2⟩ := go_spec fuel (x / 2) (by omega)
      have h3 (i : Nat) : x / 2 ^ (i + 1) = x / 2 / 2 ^ i := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      simp only [toBits.go, h0, ite_false, List.length_cons]
      refine ⟨fun i hi => ?_, by rw [h3, h2]⟩
      cases i with
      | zero => simp
      | succ i => rw [List.getElem?_cons_succ, h1 i (by omega), h3]

/-- The number before digit `i`, from the number before and including it. -/
theorem digit_step (x i : Nat) : x / 2 ^ i = 2 * (x / 2 ^ (i + 1)) + x / 2 ^ i % 2 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega

/-- The cells that `number->vector` makes. -/
abbrev digits (x : Nat) : List Val := (toBits x).map .bool

variable {H : Heap}

theorem multiply_digits_spec (id x y : Nat) (h : H[id]? = some (digits x)) (i t : Nat)
    (hi : i ≤ (toBits x).length) :
    Calls judge 0 [.vec id, .int i, .int y, .int (x / 2 ^ i * y : Nat)] ⟨H, t⟩ fun v s =>
      v = .int (x * y : Nat) ∧ s.heap = H := by
  induction i generalizing t with
  | zero => enter; simp
  | succ i ih =>
    have h1 : (digits x)[i]? = some (.bool (decide (x / 2 ^ i % 2 = 1))) := by
      rw [List.getElem?_map]; exact congrArg _ ((go_spec x x (Nat.le_refl x)).1 i hi)
    have h2 := digit_step x i
    have h3 (z : Nat) (hz : z = x / 2 ^ i * y) (t : Nat) := hz ▸ ih t (by omega)
    enter [h, h1]
    split
    · refine h3 _ ?_ _
      rw [h2, show x / 2 ^ i % 2 = 1 by assumption]; grind
    · refine h3 _ ?_ _
      rw [h2, show x / 2 ^ i % 2 = 0 by omega]; grind

/-- The heap has grown from `H`. -/
def Grown (H : Heap) (s : State) : Prop := ∃ H', s.heap = H ++ H'

theorem Grown.trans {s s' : State} (h : Grown H s) (h' : Grown s.heap s') : Grown H s' := by
  obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'; exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩

theorem multiply_spec (x y t : Nat) : Calls judge 1 [.int x, .int y] ⟨H, t⟩ fun v s =>
    v = .int (x * y : Nat) ∧ Grown H s := by
  enter
  have h := multiply_digits_spec (H := H ++ [digits x]) H.length x y get_last
  have h1 := h (toBits x).length
  rw [show x / 2 ^ (toBits x).length = 0 from (go_spec x x (Nat.le_refl x)).2, Nat.zero_mul] at h1
  exact (h1 _ (Nat.le_refl _)).mono fun v s ⟨h2, h3⟩ => ⟨h2, _, h3⟩

end BetterBound.Problems.ErdosStraus
