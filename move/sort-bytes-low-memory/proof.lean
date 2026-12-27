import BetterBound.Problems.SortBytesLowMemory
import BetterBound.Certify

/-! # The starting program for `sort-bytes-low-memory`

A pass goes from the end of the list to its start and swaps neighbours that are out of
order, so it brings the smallest number to the front. As many passes as there are numbers
sort the list.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.SortBytesLowMemory BetterBound.Problems.SortBytes

namespace Submission

def program : Program := scheme_file! "program.scm"

/-! ## Bubble sort on lists -/

/-- Put `c` in front of `l`, or behind the first number of `l` if that is smaller. -/
def front (c : Nat) : List Nat → List Nat
  | [] => [c]
  | y :: r => if y < c then y :: c :: r else c :: y :: r

/-- A pass brings the smallest number to the front. -/
def pass (l : List Nat) : List Nat := l.foldr front []

def passes : Nat → List Nat → List Nat
  | 0, l => l
  | k + 1, l => passes k (pass l)

theorem front_perm (c l) : (front c l).Perm (c :: l) := by
  cases l with
  | nil => exact .refl _
  | cons y r =>
    simp only [front]; split
    · exact .swap c y r
    · exact .refl _

theorem pass_perm (l) : (pass l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons c l ih => exact (front_perm c _).trans (ih.cons c)

theorem passes_perm (k l) : (passes k l).Perm l := by
  induction k generalizing l with
  | zero => exact .refl _
  | succ k ih => exact (ih _).trans (pass_perm l)

theorem length_pass (l : List Nat) : (pass l).length = l.length := (pass_perm l).length_eq

/-- The first number after a pass is the smallest. -/
theorem pass_first (c : Nat) (l : List Nat) :
    ∃ m r, pass (c :: l) = m :: r ∧ ∀ a ∈ c :: l, m ≤ a := by
  induction l generalizing c with
  | nil => exact ⟨c, [], rfl, by simp⟩
  | cons y l ih =>
    obtain ⟨m, r, h, hm⟩ := ih y
    rw [show pass (c :: y :: l) = front c (pass (y :: l)) from rfl, h, front]
    split
    · exact ⟨m, _, rfl, List.forall_mem_cons.mpr ⟨by omega, hm⟩⟩
    · exact ⟨c, _, rfl, List.forall_mem_cons.mpr ⟨by omega, fun a ha => by have := hm a ha; omega⟩⟩

/-- Later passes leave the smallest number where it is. -/
theorem passes_cons (k m l) (h : ∀ a ∈ l, m ≤ a) : passes k (m :: l) = m :: passes k l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have hp : ∀ a ∈ pass l, m ≤ a := fun a ha => h a ((pass_perm l).mem_iff.mp ha)
    have : pass (m :: l) = m :: pass l := by
      show front m (pass l) = _
      cases hl : pass l with
      | nil => rfl
      | cons y r => rw [front, ite_eq_right (by have := hp y (by simp [hl]); omega)]
    rw [passes, this, ih _ hp, passes]

theorem passes_sorted (n : Nat) : ∀ l : List Nat, l.length = n → (passes n l).Pairwise (· ≤ ·) := by
  induction n with
  | zero => intro l h; rw [List.eq_nil_of_length_eq_zero h]; exact .nil
  | succ n ih =>
    intro l h
    obtain ⟨c, l, rfl⟩ := List.exists_cons_of_length_eq_add_one h
    obtain ⟨m, r, hp, hm⟩ := pass_first c l
    have hmem : ∀ a ∈ r, m ≤ a := fun a ha =>
      hm a ((pass_perm (c :: l)).mem_iff.mp (by simp [hp, ha]))
    have hl : r.length = n := by
      have := length_pass (c :: l); rw [hp] at this; simp at this h; omega
    rw [passes, hp, passes_cons _ _ _ hmem]
    exact .cons (fun a ha => hmem a ((passes_perm n r).mem_iff.mp ha)) (ih r hl)

/-! ## The program does that -/

/-- The cells of a vector that holds the numbers `l`. -/
def nums (l : List Nat) : List Val := l.map fun n : Nat => .int n

@[simp, wp] theorem length_nums (l) : (nums l).length = l.length := List.length_map _

/-- Numbers from 0 to 255. -/
def Small (l : List Nat) : Prop := ∀ a ∈ l, a < 256

theorem swap_spec (D : List Nat) (c y : Nat) (R : List Nat) (t : Nat) :
    Calls program 0 [.vec 0, .int D.length, .int (D.length + 1 : Nat)]
      ⟨[nums (D ++ c :: y :: R)], t⟩ fun _ s => s = ⟨[nums (D ++ y :: c :: R)], t + 14⟩ := by
  have h0 : (nums (D ++ c :: y :: R))[D.length]? = some (.int c) := by simp [nums]
  have h1 : (nums (D ++ c :: y :: R))[D.length + 1]? = some (.int y) := by simp [nums]
  enter [h0, h1]
  simp [nums]

/-- What one place costs in a pass over a list of `m` numbers: 47 steps, 7 of them for
comparing two numbers below 256, and three subtractions from a place. -/
def place (m : Nat) : Nat := 47 + 3 * m.log2

/-- From place `D.length` down, with the rest `y :: R` already done. -/
theorem pass_spec (m n : Nat) (hm : n ≤ m) : ∀ (D : List Nat) (y : Nat) (R : List Nat) (t : Nat), D.length = n →
    Small D → y < 256 →
    Calls program 1 [.vec 0, .int D.length] ⟨[nums (D ++ y :: R)], t⟩ fun _ s =>
      s.heap = [nums (D.foldr front (y :: R))] ∧ s.steps ≤ t + n * place m + 4 := by
  induction n with
  | zero =>
    intro D y R t hD _ _
    rw [List.eq_nil_of_length_eq_zero hD]
    enter
    simp
  | succ n ih =>
    intro D y R t hD hs hy
    obtain ⟨D, c, rfl⟩ : ∃ D' c, D = D' ++ [c] := by
      rcases List.eq_nil_or_concat D with h | ⟨D', c, h⟩
      · simp [h] at hD
      · exact ⟨D', c, by simpa using h⟩
    have hD : D.length = n := by simpa using hD
    have hc : c < 256 := hs c (by simp)
    have hs' : Small D := fun a ha => hs a (by simp [ha])
    have h0 : (nums (D ++ c :: y :: R))[D.length]? = some (.int c) := by simp [nums]
    have h1 : (nums (D ++ c :: y :: R))[D.length + 1]? = some (.int y) := by simp [nums]
    have ih := ih (by omega)
    have he : shorter y c ≤ 7 := shorter_le (by omega)
    have h3 : longest (D.length + 1 : Nat) 1 D.length ≤ m.log2 := longest_log (by omega) (by omega) (by omega)
    have hr : (n + 1) * place m = n * place m + (47 + 3 * m.log2) := Nat.succ_mul ..
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append, List.foldr_append, List.foldr_cons, List.foldr_nil, front]
    enter [h0, h1]
    rw [ite_eq_left (by omega)]
    split
    · next hyc =>
      refine (swap_spec D c y R _).mono ?_
      rintro _ _ rfl
      step
      exact (ih D y (c :: R) _ hD hs' hy).mono fun v s h => ⟨h.1, by have := h.2; omega⟩
    · next hyc =>
      exact (ih D c (y :: R) _ hD hs' hc).mono fun v s h => ⟨h.1, by have := h.2; omega⟩

theorem pass_all (l : List Nat) (hl : Small l) (t : Nat) :
    Calls program 1 [.vec 0, .int ((l.length : Int) - 1)] ⟨[nums l], t⟩ fun _ s =>
      s.heap = [nums (pass l)] ∧ s.steps ≤ t + l.length * place l.length + 4 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨D, c, rfl⟩
  · enter; simp [pass]
  · rw [List.concat_eq_append] at hl ⊢
    rw [show ((D ++ [c]).length : Int) - 1 = (D.length : Nat) by simp]
    refine (pass_spec (D ++ [c]).length _ (by simp) D c [] t rfl (fun a ha => hl a (by simp [ha]))
      (hl c (by simp))).mono fun v s h => ⟨by rw [h.1]; simp [pass, front], ?_⟩
    have := Nat.mul_le_mul_right (place (D ++ [c]).length) (show D.length ≤ (D ++ [c]).length by simp)
    have := h.2; omega

/-- What one pass costs in all, over a list of `m` numbers. -/
def onePass (m : Nat) : Nat := m * place m + 18 + 2 * m.log2

theorem passes_spec (k : Nat) : ∀ (l : List Nat) (t : Nat), Small l → k ≤ l.length →
    Calls program 2 [.vec 0, .int k] ⟨[nums l], t⟩ fun v s => v = .vec 0 ∧
      s.heap = [nums (passes k l)] ∧ s.steps ≤ t + k * onePass l.length + 5 := by
  induction k with
  | zero =>
    intro l t _ _
    enter; simp [passes]
  | succ k ih =>
    intro l t hl hk
    have h2 : longest (k + 1 : Nat) 1 k ≤ l.length.log2 := longest_log (by omega) (by omega) (by omega)
    have h3 : longest l.length 1 (l.length - 1) ≤ l.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hr : (k + 1) * onePass l.length =
        k * onePass l.length + (l.length * place l.length + 18 + 2 * l.length.log2) := Nat.succ_mul ..
    enter
    refine (pass_all l hl _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, hs⟩
    step
    refine (ih (pass l) _ (fun a ha => hl a ((pass_perm l).mem_iff.mp ha))
      (by rw [length_pass]; omega)).mono fun v s ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩
    rw [length_pass] at h3; simp only at hs; omega

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (l : List Nat) (hl : Small l) : program.Answers (args l) fun d n =>
    Correct l d ∧ n ≤ l.length * onePass l.length + 9 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_nats]
  enter
  refine (passes_spec l.length l _ hl (Nat.le_refl _)).mono fun v s ⟨h1, h2, h3⟩ =>
    ⟨.nums (passes l.length l), ?_, ⟨_, rfl, passes_perm _ _, passes_sorted _ _ rfl⟩, by omega⟩
  rw [h1, h2]
  exact ⟨_, _, rfl, rfl, showsAll_nats _ _⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Fin 256)

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

theorem small (x : List (Fin 256)) : Small (x.map Fin.val) := by
  intro n hn; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hn; exact k.isLt

/-- The program's bound, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * onePass n + 9 =
    Lists.polyAt [9, 18, 47] n + Lists.polyAt [0, 2, 3] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, onePass, place, one_mul, add_zero]; ring

/-- The program takes at most 162,932,420 steps on average. -/
theorem certified : Certified SortBytes.problem program 162932420 1 :=
  sizedBy.certify [9, 18, 47] [0, 2, 3] 1 0 11 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec _ (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (List.map Fin.val x).length = size x from List.length_map _, bound] at h2
      exact h2⟩)
    (by decide +kernel)

/-- The program's proof for `sort-bytes` is one here too. -/
theorem certificate : Certified SortBytesLowMemory.problem program 162932420 1 :=
  { certified with behaves := by change Program.Without makers program; decide +kernel }

end Submission
