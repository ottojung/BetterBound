import BetterBound.Problems.BalancedBrackets
import BetterBound.Certify

/-! # The starting program for `balanced-brackets`

It goes along the vector and counts how many brackets are open. A closing bracket when none is
open spoils the row, and so does an open one at the end. It always reads the whole vector.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.BalancedBrackets

namespace Submission

def program : Program := scheme_file! "program.scm"

/-! ## Counting open brackets on lists -/

/-- With `d` brackets open, `x` closes them all, and never closes one that is not
open. -/
def closes : Nat → List Bool → Bool
  | d, [] => d == 0
  | d, true :: x => closes (d + 1) x
  | 0, false :: _ => false
  | d + 1, false :: x => closes d x

/-- A balanced row changes nothing about what the brackets after it must do. -/
theorem closes_append {a : List Bool} (h : Balanced a) : ∀ d x, closes d (a ++ x) = closes d x := by
  induction h with
  | empty => exact fun _ _ => rfl
  | pair a b _ _ iha ihb =>
    intro d x
    have : true :: a ++ false :: b ++ x = true :: (a ++ (false :: (b ++ x))) := by simp
    rw [this, closes, iha, closes, ihb]

/-- With one bracket more open, `x` is a balanced row, the bracket that closes
it, and a rest that closes the others. -/
theorem split_of_closes : ∀ (n : Nat) (x : List Bool), x.length ≤ n → ∀ d, closes (d + 1) x = true →
    ∃ a b, x = a ++ false :: b ∧ Balanced a ∧ closes d b = true := by
  intro n
  induction n with
  | zero =>
    intro x hx d h
    match x with
    | [] => simp [closes] at h
  | succ n ih =>
    intro x hx d h
    match x with
    | [] => simp [closes] at h
    | false :: x => exact ⟨[], x, rfl, .empty, h⟩
    | true :: x =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hx
      obtain ⟨a, b, rfl, ha, hb⟩ := ih x hx (d + 1) h
      obtain ⟨a', b', rfl, ha', hb'⟩ := ih b (by simp at hx; omega) d hb
      exact ⟨true :: a ++ false :: a', b', by simp, .pair a a' ha ha', hb'⟩

theorem closes_iff (x : List Bool) : closes 0 x = true ↔ Balanced x := by
  constructor
  · intro h
    have : ∀ (n : Nat) (x : List Bool), x.length ≤ n → closes 0 x = true → Balanced x := by
      intro n
      induction n with
      | zero =>
        intro x hx _
        match x with
        | [] => exact .empty
      | succ n ih =>
        intro x hx h
        match x with
        | [] => exact .empty
        | true :: x =>
          obtain ⟨a, b, rfl, ha, hb⟩ := split_of_closes _ x (Nat.le_refl _) 0 h
          exact .pair a b ha (ih b (by simp at hx; omega) hb)
    exact this _ x (Nat.le_refl _) h
  · intro h
    have := closes_append h 0 []
    simpa [closes] using this

/-! ## The program does that -/

/-- What a round costs on a vector of `n` cells: 24 steps, and three operations on numbers up to
`n`. -/
def round (n : Nat) : Nat := 24 + 3 * n.log2

/-- `scan` with the brackets `y` still to come and `d` open. -/
theorem scan_spec (x y : List Bool) (i d t : Nat) (good : Bool) (hy : x.drop i = y)
    (hi : i + y.length = x.length) (hd : d ≤ i) :
    Calls program 0 [.vec 0, .int i, .int d, .bool good] ⟨[x.map .bool], t⟩ fun v s =>
      v = .bool (good && closes d y) ∧
        s.steps ≤ t + y.length * round x.length + x.length.log2 + 11 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction y generalizing i d t good with
  | nil =>
    obtain rfl : i = x.length := by simpa using hi
    enter
    cases good
    · simp; omega
    · step
      exact ⟨rfl, by omega⟩
  | cons c y ih =>
    simp only [List.length_cons] at hi
    have hlt : i < x.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.cons.injEq] at hy
    have hc : (x.map Val.bool)[i]? = some (.bool c) := by simp [hlt, hy.1]
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hr : (y.length + 1) * round x.length = y.length * round x.length + (24 + 3 * x.length.log2) :=
      Nat.succ_mul ..
    have ih := fun d t good hd => ih (i + 1) d t good hy.2 (by omega) hd (shorter_log (by omega))
    rw [List.length_cons]
    enter [hc]
    rw [ite_eq_right (by omega)]
    cases c with
    | true =>
      have h2 : longest d 1 (d + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
      step
      exact (ih _ _ _ (by omega)).mono fun v s ⟨h3, h4⟩ => ⟨h3, by omega⟩
    | false =>
      step
      cases d with
      | zero =>
        step
        exact (ih 0 _ _ (by omega)).mono fun v s ⟨h3, h4⟩ => ⟨by simp [h3, closes], by omega⟩
      | succ d =>
        have h2 : longest (d + 1 : Nat) 1 d ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
        step
        exact (ih _ _ _ (by omega)).mono fun v s ⟨h3, h4⟩ => ⟨h3, by omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (x : List Bool) : program.Answers (args x) fun d n =>
    Correct x d ∧ n ≤ x.length * round x.length + x.length.log2 + 12 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_bools]
  enter
  exact (scan_spec x x 0 0 _ true rfl (by omega) (by omega)).mono fun v s ⟨h1, h2⟩ =>
    ⟨.bool _, h1, Data.says_bool (by simpa using closes_iff x), by omega⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Bool)

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

/-- The program's bound, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * round n + n.log2 + 12 =
    Lists.polyAt [12, 24] n + Lists.polyAt [1, 3] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, round, one_mul, add_zero]; ring

/-- The program takes at most 56,885 steps on average. -/
theorem certificate : Certified problem program 56885 1 :=
  sizedBy.certify [12, 24] [1, 3] 1 0 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, le_of_le_of_eq h2 (bound _)⟩)
    (by decide +kernel)

end Submission
