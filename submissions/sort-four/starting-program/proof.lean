import BetterBound.Problems.SortFour
import BetterBound.Certify

/-! # The starting program for `sort-four`

It compares neighbours six times, as bubble sort does, and swaps them where they are out of order.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.SortFour

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- The cells of a vector that holds the numbers `l`. -/
def nums (l : List Nat) : List Val := l.map fun n : Nat => .int n

/-- Puts the numbers at places `i` and `j` in order. -/
theorem order {w a b m M i j : Nat} (l : List Nat) (hi : l[i]? = some a) (hj : l[j]? = some b)
    (ha : a < 2 ^ w) (hm : min a b = m) (hM : max a b = M) (t : Nat) :
    Calls program 0 [.vec 0, .int i, .int j] ⟨[nums l], t⟩ fun _ s =>
      s.heap = [nums ((l.set i m).set j M)] ∧ s.steps ≤ t + w + 19 := by
  subst hm hM
  have := shorter_le (a := b) (b := a) (k := w) (by rw [Nat.pow_succ]; omega)
  have h0 : (nums l)[i]? = some (.int a) := by simp [nums, hi]
  have h1 : (nums l)[j]? = some (.int b) := by simp [nums, hj]
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  enter [h0, h1]
  split
  · next h =>
    rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
    simp [nums, hi', hj']
    omega
  · next h =>
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega), List.set_getElem_self,
      List.set_getElem_self]
    exact ⟨rfl, by omega⟩

/-- Two numbers in order are the same numbers. -/
theorem two (a b : Nat) (l : List Nat) : (min a b :: max a b :: l).Perm (a :: b :: l) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · rw [Nat.min_eq_right h, Nat.max_eq_left h]; exact .swap a b l

/-- The program is right on numbers below 2^w, and this is how many steps it takes at most. -/
theorem spec (w a b c d : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hc : c < 2 ^ w) (hd : d < 2 ^ w) :
    program.Answers (args a b c d) fun e n => Correct a b c d e ∧ n ≤ 6 * w + 121 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_nats]
  -- the numbers after each of the six comparisons
  have p1 := two a b [c, d]
  have p2 := ((two (max a b) c [d]).cons (min a b)).trans p1
  generalize hm : min a b = m at *
  generalize hM : max a b = M at *
  have p3 := (((two (max M c) d []).cons (min M c)).cons m).trans p2
  generalize hn : min M c = n at *
  generalize hN : max M c = N at *
  generalize hy : min N d = y at *
  generalize hz : max N d = z at *
  have p4 := (two m n [y, z]).trans p3
  have p5 := ((two (max m n) y [z]).cons (min m n)).trans p4
  generalize hm' : min m n = m' at *
  generalize hM' : max m n = M' at *
  have p6 := (two m' (min M' y) [max M' y, z]).trans p5
  enter
  refine (order (w := w) (i := 0) (j := 1) [a, b, c, d] rfl rfl ha hm hM _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, h1⟩
  dsimp only at h1
  step
  refine (order (w := w) (i := 1) (j := 2) [m, M, c, d] rfl rfl (by omega) hn hN _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, h2⟩
  dsimp only at h2
  step
  refine (order (w := w) (i := 2) (j := 3) [m, n, N, d] rfl rfl (by omega) hy hz _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, h3⟩
  dsimp only at h3
  step
  refine (order (w := w) (i := 0) (j := 1) [m, n, y, z] rfl rfl (by omega) hm' hM' _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, h4⟩
  dsimp only at h4
  step
  refine (order (w := w) (i := 1) (j := 2) [m', M', y, z] rfl rfl (by omega) rfl rfl _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, h5⟩
  dsimp only at h5
  step
  refine (order (w := w) (i := 0) (j := 1) [m', min M' y, max M' y, z] rfl rfl (by omega) rfl rfl _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, h6⟩
  dsimp only at h6
  step
  refine ⟨.nums [min m' (min M' y), max m' (min M' y), max M' y, z], ?_, ⟨_, rfl, p6, ?_⟩, ?_⟩
  · exact ⟨0, _, rfl, rfl, showsAll_nats _ _⟩
  · simp; omega
  · omega

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 10 := sizedBy_sized Four 10

/-- The program takes at most 181 steps on average. -/
theorem certificate : Certified problem program 181 1 :=
  sizedBy.certify [121, 6] [] 0 0 0 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 x.2.1.isLt x.2.2.1.isLt x.2.2.2.1.isLt
      x.2.2.2.2.isLt).mono fun d n ⟨h1, h2⟩ => ⟨h1, by simp only [Lists.polyAt, size]; omega⟩)
    (by decide +kernel)

end Submission
