import BetterBound.ExecTactic
import BetterBound.SpaceBySteps
import BetterBound.Problems.RepeatedNumber.Task

/-!
# The reference program for `repeated-number` and `repeated-number-low-memory`

It compares every number with every later one, all 16 digits each time, and never
stops early. It makes no vector and keeps only a few counters, so it also meets
the memory limit of `repeated-number-low-memory`. This file uses only Lean's core
library.
-/

namespace BetterBound.Problems.RepeatedNumber

open BetterBound BetterBound.Scheme BetterBound.Exec

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (repeated-number row)
  (define len (vector-length row))
  (define one 1)
  (define first 0)
  (define after 0)
  (define p 0)
  (define q 0)
  (define a 0)
  (define b 0)
  (define same 0)
  (define found 0)
  ; compare the digits from p up to after with those from q on
  (define (compare)
    (if (not (= p after))
        (begin
          (set! a (vector-ref row p))
          (set! b (vector-ref row q))
          (if (not (= a b))
              (set! same 0))
          (set! p (+ p 1))
          (set! q (+ q 1))
          (compare))))
  ; compare the number at first with every number from q on
  (define (each-later)
    (if (not (= q len))
        (begin
          (set! p first)
          (set! same 1)
          (compare)
          (if (= same one)
              (set! found 1))
          (each-later))))
  (define (each-first)
    (if (not (= first len))
        (begin
          (set! after (+ first 16))
          (set! q after)
          (each-later)
          (set! first after)
          (each-first))))
  (each-first)
  found)"

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

scheme_stmts reference

section Loops

variable {xs : List Nat} (hxs : ∀ n ∈ xs, n < 65536) {Q R : Env → Prop}
include hxs

omit hxs in
/-- `compare` with `m` more digits of number `i` and number `j` to compare. -/
theorem compare_spec {i j n n' : Nat} (hn : At (numbersRow 16 xs) (i * 16) 16 n)
    (hn' : At (numbersRow 16 xs) (j * 16) 16 n') {l f : Val} : ∀ m k a b s st, k + m = 16 → s ≤ 1 →
    (∀ a b s' st', s' ≤ 1 →
      (s' = 1 ↔ s = 1 ∧ ∀ t, k ≤ t → t < 16 → bit (digits 16 n) t = bit (digits 16 n') t) →
      st' ≤ st + 9 * m + 1 →
      Q ⟨[.vec 0, l, N 1, N (i * 16), N (i * 16 + 16), N (i * 16 + 16), N (j * 16 + 16), a, b, N s', f],
        [numbersRow 16 xs], st'⟩) →
    WP reference.stmt.compare Q R ⟨[.vec 0, l, N 1, N (i * 16), N (i * 16 + 16), N (i * 16 + k),
      N (j * 16 + k), a, b, N s, f], [numbersRow 16 xs], st⟩ := by
  have i1 := hn.inside
  have i2 := hn'.inside
  intro m
  induction m with
  | zero =>
    intro k a b s st hk hs hQ
    obtain rfl : k = 16 := by omega
    wp_loop
    exact hQ _ _ _ _ hs (by simp; intros; omega) (by omega)
  | succ m ih =>
    intro k a b s st hk hs hQ
    have e1 := hn.same k (by omega)
    have e2 := hn'.same k (by omega)
    have key : (∀ t, k ≤ t → t < 16 → bit (digits 16 n) t = bit (digits 16 n') t) ↔
        bit (numbersRow 16 xs) (i * 16 + k) = bit (numbersRow 16 xs) (j * 16 + k) ∧
        ∀ t, k + 1 ≤ t → t < 16 → bit (digits 16 n) t = bit (digits 16 n') t := by
      rw [e1, e2]
      constructor
      · exact fun h => ⟨h k (Nat.le_refl _) (by omega), fun t h1 h2 => h t (by omega) h2⟩
      · rintro ⟨h, h'⟩ t h1 h2
        rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
        · exact h' t h1 h2
        · exact h
    rw [key] at hQ
    wp_loop <;> refine ih (k + 1) _ _ _ _ (by omega) (by omega) fun a b s' st' h1 h2 h3 => ?_ <;>
      refine hQ _ _ _ _ h1 ?_ (by clear h2 key; omega) <;> rw [h2]
    · simp [h_2]
    · simp [h_2]

/-- `each-later` with the numbers `ys` still to come. -/
theorem later_spec {i : Nat} (hi : i < xs.length) : ∀ ys j q p a b s f st,
    q = j * 16 → xs.drop j = ys → j + ys.length = xs.length → f ≤ 1 →
    (∀ p a b s f' st', f' ≤ 1 → (f' = 1 ↔ f = 1 ∨ xs[i] ∈ ys) → st' ≤ st + 151 * ys.length + 1 →
      Q ⟨[.vec 0, N (xs.length * 16), N 1, N (i * 16), N (i * 16 + 16), p, N (xs.length * 16), a, b,
        s, N f'], [numbersRow 16 xs], st'⟩) →
    WP reference.stmt.«each-later» Q R ⟨[.vec 0, N (xs.length * 16), N 1, N (i * 16),
      N (i * 16 + 16), p, N q, a, b, s, N f], [numbersRow 16 xs], st⟩ := by
  intro ys
  induction ys with
  | nil =>
    intro j q p a b s f st hq hy hj hf hQ
    subst hq
    simp only [List.length_nil] at hj hQ
    wp_loop
    wp_exact hQ _ _ _ _ f (st + 1) hf (by simp) (by omega)
  | cons n ys ih =>
    intro j q p a b s f st hq hy hj hf hQ
    subst hq
    simp only [List.length_cons] at hj hQ
    have hlt : j < xs.length := by omega
    rw [List.drop_eq_getElem_cons hlt] at hy
    injection hy with hn hy
    have hx := at_numbersRow (w := 16) hlt
    rw [hn] at hx
    wp_loop
    refine compare_spec (at_numbersRow hi) hx 16 0 _ _ 1 _ rfl (by omega) ?_
    intro a b s st₁ h1 h2 h3
    have h2 : s = 1 ↔ xs[i] = n := by
      rw [h2]
      constructor
      · exact fun h => digits_inj (hxs _ (List.getElem_mem hi)) (hn ▸ hxs _ (List.getElem_mem hlt))
          fun k hk => h.2 k (by omega) hk
      · rintro h; exact ⟨rfl, fun t _ _ => by rw [h]⟩
    wp <;> refine ih (j + 1) _ _ _ _ _ _ _ (by omega) hy (by omega) (by omega) fun p a b s f' st' h4 h5 h6 => ?_ <;>
      refine hQ _ _ _ _ _ _ h4 ?_ (by clear h5 h2; omega) <;> rw [h5, List.mem_cons]
    · simp [h2.mp h_2]
    · have : xs[i] ≠ n := fun h => h_2 (h2.mpr h)
      simp [this]

omit hxs in
theorem repeated_cons (n : Nat) (ys : List Nat) : Repeated (n :: ys) ↔ n ∈ ys ∨ Repeated ys := by
  constructor
  · rintro ⟨m, a, b, c, h⟩
    match a with
    | [] =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact .inl (by rw [h.1, h.2]; simp)
    | a₀ :: a =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact .inr ⟨m, a, b, c, by simpa using h.2⟩
  · rintro (h | ⟨m, a, b, c, h⟩)
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem h
      exact ⟨n, [], b, c, rfl⟩
    · exact ⟨m, n :: a, b, c, by rw [h]; rfl⟩

/-- `each-first` with the numbers `ys` still to come. The bound on the steps is
stated twice over, because the pairs are half of the square. -/
theorem first_spec : ∀ ys i r e p q a b s f st,
    r = i * 16 → xs.drop i = ys → i + ys.length = xs.length → f ≤ 1 →
    (∀ e p q a b s f' st', f' ≤ 1 → (f' = 1 ↔ f = 1 ∨ Repeated ys) →
      2 * st' ≤ 2 * st + 151 * ys.length * ys.length + 2 →
      Q ⟨[.vec 0, N (xs.length * 16), N 1, N (xs.length * 16), e, p, q, a, b, s, N f'],
        [numbersRow 16 xs], st'⟩) →
    WP reference.stmt.«each-first» Q R ⟨[.vec 0, N (xs.length * 16), N 1, N r,
      e, p, q, a, b, s, N f], [numbersRow 16 xs], st⟩ := by
  intro ys
  induction ys with
  | nil =>
    intro i r e p q a b s f st hr hy hi hf hQ
    subst hr
    simp only [List.length_nil] at hi hQ
    have : ¬ Repeated [] := by rintro ⟨n, a, b, c, h⟩; simp at h
    wp_loop
    wp_exact hQ _ _ _ _ _ _ f (st + 1) hf (by simp [this]) (by omega)
  | cons n ys ih =>
    intro i r e p q a b s f st hr hy hi hf hQ
    subst hr
    have hsq : 151 * (ys.length + 1) * (ys.length + 1) =
        151 * ys.length * ys.length + 302 * ys.length + 151 := by
      simp only [Nat.mul_add, Nat.add_mul]; omega
    simp only [List.length_cons] at hi hQ
    rw [hsq] at hQ
    have hlt : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons hlt] at hy
    injection hy with hn hy
    wp_loop
    refine later_spec hxs hlt ys (i + 1) _ _ _ _ _ _ _ (by omega) hy (by omega) hf ?_
    intro p a b s f₁ st₁ h1 h2 h3
    rw [hn] at h2
    wp
    refine ih (i + 1) _ _ _ _ _ _ _ _ _ (by omega) hy (by omega) h1 ?_
    intro e p q a b s f' st' h4 h5 h6
    refine hQ _ _ _ _ _ _ _ _ h4 ?_ (by clear h5 h2; omega)
    rw [h5, h2, repeated_cons, or_assoc]

end Loops

/-- The reference program answers every list of n numbers in at most
`151 n² / 2 + 13` steps. -/
theorem reference_spec (xs : List Nat) (hxs : ∀ n ∈ xs, n < 65536) :
    ∃ f, (run reference.code f (init xs)).status = .halted ∧
      2 * (run reference.code f (init xs)).steps ≤ 151 * xs.length * xs.length + 26 ∧
      Correct xs (run reference.code f (init xs)) := by
  have key : ∃ f, (run reference.code f (init xs)).status = .halted ∧
      (run reference.code f (init xs)).steps ≤ (151 * xs.length * xs.length + 26) / 2 ∧
      Correct xs (run reference.code f (init xs)) := by
    wp_program reference
    rw [length_numbersRow]
    refine first_spec hxs xs 0 _ _ _ _ _ _ _ _ _ (by omega) rfl (by omega) (by omega) ?_
    intro e p q a b s f st h1 h2 h3
    wp
    exact ⟨by clear h2; simp only; omega,
      fun t ht _ => flag_answers h1 (by rw [h2]; simp) (ht 0 _ rfl)⟩
  obtain ⟨f, h1, h2, h3⟩ := key
  exact ⟨f, h1, by omega, h3⟩

/-- The program makes no vector and converts nothing, so its bound on steps
bounds its memory too: at most a constant times the digits of n, plus one. -/
theorem reference_memory :
    LogMemory reference.code (fun xs : { xs : List Nat // ∀ n ∈ xs, n < 65536 } => init xs.1)
      (fun xs => xs.1.length) := by
  refine logMemory_of_steps (p := reference.code)
    (row := fun xs : { xs : List Nat // ∀ n ∈ xs, n < 65536 } => numbersRow 16 xs.1)
    (size := fun xs => xs.1.length) 16 256 8 2 (by decide +kernel) (by decide) fun xs => ?_
  obtain ⟨f, h1, h2, -⟩ := reference_spec xs.1 xs.2
  refine ⟨f, h1, ?_⟩
  change 16 + (numbersRow 16 xs.1).length + (run reference.code f (init xs.1)).steps < _
  rw [length_numbersRow]
  have : 256 * (xs.1.length + 1) ^ 2 =
      151 * xs.1.length * xs.1.length + 105 * xs.1.length * xs.1.length + 512 * xs.1.length + 256 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one,
      Nat.mul_assoc]
    omega
  omega

end BetterBound.Problems.RepeatedNumber
