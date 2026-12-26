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

namespace Judging

/-! ## Binary digits -/

/-- Digit `i` of `x`, and nothing is left after the last one. -/
theorem go_spec : ∀ fuel x, x ≤ fuel →
    (∀ i, i < (toBits.go fuel x).length →
        (toBits.go fuel x)[i]? = some (decide (x / 2 ^ i % 2 = 1))) ∧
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

theorem divide_digits_spec (id x d : Nat) (h : H[id]? = some (digits x)) (i r t : Nat)
    (hi : i ≤ (toBits x).length) (c : Nat) (hr : r < d) (hx : x / 2 ^ i = d * c + r) :
    Calls judge 2 [.vec id, .int i, .int d, .int c, .int r] ⟨H, t⟩ fun v s =>
      v = .vec H.length ∧ s.heap = H ++ [[.int (x / d : Nat), .int (x % d : Nat)]] := by
  induction i generalizing c r t with
  | zero =>
    rw [Nat.pow_zero, Nat.div_one] at hx
    have h1 : x / d = c := by
      rw [hx, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    have h2 : x % d = r := by rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    enter
    simp [h1, h2]
  | succ i ih =>
    have h1 : (digits x)[i]? = some (.bool (decide (x / 2 ^ i % 2 = 1))) := by
      rw [List.getElem?_map]; exact congrArg _ ((go_spec x x (Nat.le_refl x)).1 i hi)
    have h2 := digit_step x i
    have h3 : d * (c + c) = d * c + d * c := Nat.mul_add ..
    have h4 : d * (c + c + 1) = d * c + d * c + d := by rw [Nat.mul_succ, h3]
    enter [h, h1]
    split
    · next hb =>
      split
      · exact ih _ _ (by omega) _ (by omega) (by omega)
      · rw [show ((r + (r + 1) : Nat) : Int) - d = (r + (r + 1) - d : Nat) by omega]
        exact ih _ _ (by omega) (c + (c + 1)) (by omega) (by rw [← Nat.add_assoc c]; omega)
    · next hb =>
      split
      · exact ih _ _ (by omega) _ (by omega) (by omega)
      · rw [show ((r + r : Nat) : Int) - d = (r + r - d : Nat) by omega]
        exact ih _ _ (by omega) (c + (c + 1)) (by omega) (by rw [← Nat.add_assoc c]; omega)

theorem divide_spec (x d t : Nat) (hd : 0 < d) :
    Calls judge 3 [.int x, .int d] ⟨H, t⟩ fun v s =>
      ∃ id, v = .vec id ∧ s.heap[id]? = some [.int (x / d : Nat), .int (x % d : Nat)] ∧
        Grown H s := by
  enter
  exact (divide_digits_spec (H := H ++ [digits x]) H.length x d get_last (toBits x).length 0 _
    (Nat.le_refl _) 0 hd (go_spec x x (Nat.le_refl x)).2).mono
      fun v s ⟨h1, h2⟩ => ⟨_, h1, by rw [h2, get_last], _, by rw [h2, List.append_assoc]⟩

/-! ## The search -/

/-- `v` is `#t` or `#f`. With `#t`, `yes` holds, and with `#f`, `no` does. -/
def Tells (v : Val) (yes no : Prop) : Prop :=
  ∃ r, v = .bool r ∧ (r = true → yes) ∧ (r = false → no)

theorem tells_true {yes no : Prop} (h : yes) : Tells (.bool true) yes no :=
  ⟨_, rfl, fun _ => h, by simp⟩
theorem tells_false {yes no : Prop} (h : no) : Tells (.bool false) yes no :=
  ⟨_, rfl, by simp, fun _ => h⟩

theorem pair_spec {p q most : Nat} (hp : 0 < p) (hq : 0 < q) (k b t : Nat) (hb : 0 < b)
    (h : q < p * b) (hk : most < p * b - q + k) :
    Calls judge 4 [.int p, .int q, .int (q * b : Nat), .int (p * b - q : Nat), .int most]
      ⟨H, t⟩ fun v _ => Tells v (∃ b c, Pair p q b c)
        (q ≤ most → ∀ b' c, b ≤ b' → b' ≤ c → ¬ Pair p q b' c) := by
  induction k generalizing H b t with
  | zero =>
    enter
    rw [ite_eq_left (by omega)]
    exact tells_false fun h1 b' c h2 h3 => not_pair_of_lt (by omega) h2 h3
  | succ k ih =>
    by_cases h1 : most < p * b - q
    · enter [h1]
      exact tells_false fun h1 b' c h2 h3 => not_pair_of_lt (by omega) h2 h3
    enter [h1]
    refine (divide_spec (q * b) (p * b - q) _ (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨id, rfl, h2, -⟩
    step [h2]
    split
    · next h3 =>
      exact tells_true ⟨b, q * b / (p * b - q), (pair_iff hb hq h _).mpr
        (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)).symm⟩
    · next h3 =>
      have h4 : p * (b + 1) = p * b + p := Nat.mul_succ ..
      rw [show q * b + q = q * (b + 1) from rfl, show p * b - q + p = p * (b + 1) - q by omega]
      refine (ih _ _ (by omega) (by omega) (by omega)).mono
        fun v s ⟨r, h5, h6, h7⟩ => ⟨r, h5, h6, fun h8 h9 b' c h10 => ?_⟩
      by_cases h0 : b' = b
      · exact fun _ h11 => h3 (by
          rw [(pair_iff hb hq h c).mp (h0 ▸ h11)]; exact Nat.mul_mod_right ..)
      · exact h7 h8 h9 b' c (by omega)

theorem any_pair_spec {p q most : Nat} (hp : 0 < p) (hq : 0 < q) (t : Nat) :
    Calls judge 5 [.int p, .int q, .int most] ⟨H, t⟩ fun v _ =>
      Tells v (∃ b c, Pair p q b c) (q ≤ most → ∀ b c, b ≤ c → ¬ Pair p q b c) := by
  enter
  refine (divide_spec q p _ hp).mono ?_
  rintro _ ⟨_, _⟩ ⟨id, rfl, h1, -⟩
  step [h1]
  refine (multiply_spec q (q / p + 1) _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, H', rfl⟩
  have h2 : p * (q / p + 1) = p * (q / p) + p := Nat.mul_succ ..
  have h3 := Nat.div_add_mod q p
  have h4 := Nat.mod_lt q hp
  step [keep h1]
  rw [show (p : Int) - (q % p : Nat) = (p * (q / p + 1) - q : Nat) by omega]
  refine (pair_spec hp hq (most + 1) (q / p + 1) _ (Nat.succ_pos _) (by omega) (by omega)).mono
    fun v s ⟨r, h5, h6, h7⟩ => ⟨r, h5, h6, fun h8 h9 b c h10 => ?_⟩
  by_cases h0 : q / p + 1 ≤ b
  · exact h7 h8 h9 b c h0 h10
  · refine not_pair_of_le hq (Nat.le_trans (Nat.mul_le_mul_left p (by omega : b ≤ q / p)) ?_) c
    omega

theorem any_sum_spec {n most : Nat} (hn : 0 < n) (k a t : Nat) (ha : 0 < a) (hk : a + k = n + 1) :
    Calls judge 6 [.int n, .int a, .int ((4 * a : Nat) - n), .int (n * a : Nat), .int most]
      ⟨H, t⟩ fun v _ => Tells v (Representable n)
        (n * n ≤ most → ∀ a', a ≤ a' → n < 4 * a' → a' ≤ n → ∀ b c, b ≤ c →
          ¬ Pair (4 * a' - n) (n * a') b c) := by
  induction k generalizing H a t with
  | zero =>
    enter
    rw [ite_eq_left (by omega)]
    exact tells_false fun _ a' _ _ => by omega
  | succ k ih =>
    -- a is in no sum: go on
    have next (H' : Heap) (t' : Nat) (h : n * n ≤ most → n < 4 * a → ∀ b c, b ≤ c →
          ¬ Pair (4 * a - n) (n * a) b c) :
        Calls judge 6 [.int n, .int (a + 1 : Nat), .int ((4 * a : Nat) - n + 4),
          .int (n * a + n : Nat), .int most] ⟨H', t'⟩ fun v _ => Tells v (Representable n)
          (n * n ≤ most → ∀ a', a ≤ a' → n < 4 * a' → a' ≤ n → ∀ b c, b ≤ c →
            ¬ Pair (4 * a' - n) (n * a') b c) := by
      have := ih (H := H') (a + 1) t' (by omega) (by omega)
      rw [Nat.mul_succ n, show ((4 * (a + 1) : Nat) : Int) - n = (4 * a : Nat) - n + 4 by omega]
        at this
      refine this.mono fun v s ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, fun h4 h5 a' h6 => ?_⟩
      by_cases h0 : a' = a
      · exact fun h7 _ => h0 ▸ h h5 (h0 ▸ h7)
      · exact h3 h4 h5 a' (by omega)
    enter
    rw [ite_eq_right (by omega)]
    split
    · next hp =>
      have := any_pair_spec (H := H) (most := most) (show 0 < 4 * a - n by omega)
        (Nat.mul_pos hn ha)
      rw [show ((4 * a - n : Nat) : Int) = (4 * a : Nat) - n by omega] at this
      refine (this _).mono ?_
      rintro _ ⟨_, _⟩ ⟨r, rfl, h1, h2⟩
      cases r with
      | true =>
        step
        obtain ⟨b, c, h3⟩ := h1 rfl
        exact tells_true ⟨a, b, c, (splits_iff ha (by omega)).mpr h3⟩
      | false =>
        step
        exact next _ _ fun h3 _ => h2 rfl (Nat.le_trans (Nat.mul_le_mul_left n (by omega)) h3)
    · next hp => exact next _ _ fun _ h => by omega

/-! ## Any answer -/

/-- A call ends in one way only. -/
theorem calls_iff {p : Program} {f args s v} (h : Calls p f args s fun w _ => w = v) (u : Val) :
    (Calls p f args s fun w _ => w = u) ↔ v = u := by
  refine ⟨fun h' => ?_, fun e => e ▸ h⟩
  obtain ⟨g, h1, -, m, w, t, h2, rfl⟩ := h
  obtain ⟨g', h1', -, m', w', t', h2', rfl⟩ := h'
  cases h1.symm.trans h1'
  have := (eval_le (Nat.le_max_left m m') h2).symm.trans (eval_le (Nat.le_max_right m m') h2')
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact this.1

theorem calls_wp {p : Program} {f args s Q g} (h1 : p[f]? = some g)
    (h2 : args.length = g.params.length) : Calls p f args s Q ↔ WP p args g.body s Q := by
  refine ⟨fun ⟨g', h1', _, h⟩ => ?_, fun h => ⟨g, h1, h2, h⟩⟩
  cases h1.symm.trans h1'; exact h

/-- Only numbers can be compared. -/
theorem lt_int {v : Val} {s Q} : Op.lt.Runs [.int 0, v] s Q → ∃ n : Int, v = .int n := by
  cases v with
  | int n => exact fun _ => ⟨n, rfl⟩
  | bool | vec => rintro ⟨_, _, h, _⟩; simp [Op.run] at h

theorem sum_right {n a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : Nat) :
    Calls judge 7 [.int n, .int a, .int b, .int c] ⟨H, t⟩ fun v _ =>
      v = .bool (decide (4 * a * b * c = n * (b * c + a * c + a * b))) := by
  enter
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  refine (multiply_spec a b _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, -⟩
  step
  refine (multiply_spec (a * b) c _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, -⟩
  step
  refine (multiply_spec 4 (a * b * c) _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, -⟩
  step
  refine (multiply_spec (a + b) c _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, -⟩
  step
  refine (multiply_spec n ((a + b) * c + a * b) _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, -⟩
  step
  rw [show 4 * (a * b * c) = 4 * a * b * c by grind,
    show (a + b) * c + a * b = b * c + (a * c + a * b) by grind]

/-- The judge says `#t` to three values only if they are a sum. -/
theorem sum_iff (n : Nat) (u v w : Val) (t : Nat) :
    (Calls judge 7 [.int n, u, v, w] ⟨H, t⟩ fun r _ => r = .bool true) ↔
      ∃ a b c : Nat, Splits n a b c ∧ u = .int a ∧ v = .int b ∧ w = .int c := by
  constructor
  · intro h
    have h0 := h
    rw [calls_wp rfl rfl] at h0
    simp only [wp] at h0
    obtain ⟨a, rfl⟩ := lt_int h0
    by_cases ha : 0 < a <;> simp [wp, ha] at h0
    obtain ⟨b, rfl⟩ := lt_int h0
    by_cases hb : 0 < b <;> simp [wp, hb] at h0
    obtain ⟨c, rfl⟩ := lt_int h0
    by_cases hc : 0 < c <;> simp [wp, hc] at h0
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt ha)
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hb)
    obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hc)
    have ha := Int.natCast_pos.mp ha
    have hb := Int.natCast_pos.mp hb
    have hc := Int.natCast_pos.mp hc
    have := (calls_iff (sum_right ha hb hc t) _).mp h
    exact ⟨a, b, c, ⟨ha, hb, hc, by simpa using this⟩, rfl, rfl, rfl⟩
  · rintro ⟨a, b, c, ⟨ha, hb, hc, h⟩, rfl, rfl, rfl⟩
    exact (calls_iff (sum_right ha hb hc t) _).mpr (by simp [h])

/-- The search for a sum. -/
theorem no_sum_right {n : Nat} (hn : 0 < n) (id t : Nat) (h : H[id]? = some []) :
    Calls judge 8 [.int n, .vec id] ⟨H, t⟩ fun v _ =>
      Tells v (¬ Representable n) (Representable n) := by
  have search (H : Heap) (most t : Nat) := any_sum_spec (H := H) (most := most) hn n 1 t
    (by omega) (by omega)
  simp only [Nat.mul_one] at search
  enter [h]
  refine (search _ 1000 _).mono ?_
  rintro _ ⟨_, _⟩ ⟨r, rfl, h1, -⟩
  cases r with
  | true => step; exact tells_false (h1 rfl)
  | false =>
    step
    refine (multiply_spec n n _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, -⟩
    step
    refine (search _ (n * n) _).mono ?_
    rintro _ ⟨_, _⟩ ⟨r, rfl, h1, h2⟩
    cases r with
    | true => step; exact tells_false (h1 rfl)
    | false =>
      step
      refine tells_true fun h => ?_
      obtain ⟨a, h3, h4, b, c, h5, h6⟩ := (representable_iff hn).mp h
      exact h2 rfl (Nat.le_refl _) a (by omega) h3 h4 b c h5 h6

theorem right_iff {n : Nat} (hn : 0 < n) (id t : Nat) (vs : List Val) (h : H[id]? = some vs) :
    (Calls judge 8 [.int n, .vec id] ⟨H, t⟩ fun v _ => v = .bool true) ↔
      (∃ a b c : Nat, Splits n a b c ∧ vs = [.int a, .int b, .int c]) ∨
        (¬ Representable n ∧ vs = []) := by
  match vs with
  | [] =>
    obtain ⟨g, h1, h2, m, v, s, h3, r, rfl, h4, h5⟩ := no_sum_right hn id t h
    rw [calls_iff ⟨g, h1, h2, m, _, s, h3, rfl⟩]
    cases r with
    | true => simp [h4 rfl]
    | false => simp [h5 rfl]
  | [u, v, w] =>
    rw [calls_wp rfl rfl]
    step [h]
    rw [sum_iff]
    simp
  | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    rw [calls_wp rfl rfl]
    step [h]
    simp

/-- A vector holds whole numbers in the heap if and only if it does as an answer. -/
theorem putAll_eq (l : List Nat) (ds : List Data) (h : Heap) :
    (putAll ds h).1 = l.map (fun n : Nat => .int n) ↔ ds = l.map fun n : Nat => .int n := by
  induction ds generalizing l h with
  | nil => cases l <;> simp [putAll]
  | cons d ds ih =>
    cases l with
    | nil => simp [putAll]
    | cons n l => cases d <;> simp [putAll, Data.put, ih]

end Judging

open Judging in
/-- The judge says `#t` to right answers and to nothing else. -/
theorem judge_spec (n : Nat) (hn : 0 < n) (d : Data) :
    (judge.Answers (args n ++ [d]) fun e _ => e = .bool true) ↔ Correct n d := by
  have shows (H : Heap) (v : Val) : (∃ e, Shows H v e ∧ e = .bool true) ↔ v = .bool true := by
    simp [Shows]
  simp only [Program.Answers, args, List.cons_append, List.nil_append, putAll, Data.put, shows]
  show Calls judge 8 _ _ _ ↔ _
  cases d with
  | int | bool =>
    rw [calls_wp rfl rfl]
    simp [wp, Data.put, Op.run, Correct]
  | vec ds =>
    have h1 := right_iff hn _ 0 _ (get_last (h := (putAll ds []).2) (c := (putAll ds []).1))
    simp only [Data.put]
    rw [h1]
    refine or_congr (exists_congr fun a => exists_congr fun b => exists_congr fun c =>
      and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
    · rw [Data.vec.injEq]; exact putAll_eq [a, b, c] ds []
    · rw [Data.vec.injEq]; exact putAll_eq [] ds []

end BetterBound.Problems.ErdosStraus
