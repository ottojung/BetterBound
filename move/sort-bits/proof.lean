import BetterBound.Problems.SortBits
import BetterBound.Certify
import BetterBound.Library.Pairs

/-! # The starting program for `sort-bits`

A pass goes along the places before `end` and swaps neighbours that are out of order, so it
brings the largest number to the last of them. Then the next pass can end one place earlier.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.SortBits

namespace Submission

def program : Program := scheme_file! "program.scm"

/-! ## Bubble sort on lists -/

/-- What a pass over `c :: l` makes of it: it carries the larger number on. -/
def carry (c : Nat) : List Nat → List Nat
  | [] => [c]
  | y :: l => if y < c then y :: carry c l else c :: carry y l

theorem carry_perm (c l) : (carry c l).Perm (c :: l) := by
  induction l generalizing c with
  | nil => exact .refl _
  | cons y l ih =>
    simp only [carry]; split
    · exact ((ih c).cons y).trans (.swap c y l)
    · exact (ih y).cons c

/-- The last number after a pass is the largest. -/
theorem carry_last (c : Nat) (l : List Nat) :
    ∃ r m, carry c l = r ++ [m] ∧ r.length = l.length ∧ c ≤ m ∧ ∀ a ∈ r, a ≤ m := by
  induction l generalizing c with
  | nil => exact ⟨[], c, rfl, rfl, Nat.le_refl c, by simp⟩
  | cons y l ih =>
    simp only [carry]; split
    · obtain ⟨r, m, h, hl, hc, hm⟩ := ih c
      exact ⟨y :: r, m, by rw [h]; rfl, by simp [hl], hc, List.forall_mem_cons.mpr ⟨by omega, hm⟩⟩
    · obtain ⟨r, m, h, hl, hc, hm⟩ := ih y
      exact ⟨c :: r, m, by rw [h]; rfl, by simp [hl], by omega,
        List.forall_mem_cons.mpr ⟨by omega, hm⟩⟩

/-! ## The program does that -/

/-- The cells of a vector that holds the numbers `l`. -/
def nums (l : List Nat) : List Val := l.map fun n : Nat => .int n

@[simp, wp] theorem length_nums (l) : (nums l).length = l.length := List.length_map _

/-- Numbers 0 and 1. -/
def Small (l : List Nat) : Prop := ∀ a ∈ l, a < 2

theorem swap_spec (D : List Nat) (c y : Nat) (R : List Nat) (t : Nat) :
    Calls program 0 [.vec 0, .int D.length, .int (D.length + 1 : Nat)]
      ⟨[nums (D ++ c :: y :: R)], t⟩ fun _ s => s = ⟨[nums (D ++ y :: c :: R)], t + 14⟩ := by
  have h0 : (nums (D ++ c :: y :: R))[D.length]? = some (.int c) := by simp [nums]
  have h1 : (nums (D ++ c :: y :: R))[D.length + 1]? = some (.int y) := by simp [nums]
  enter [h0, h1]
  simp [nums]

/-- What a place costs in a pass over a list of `n` numbers: 42 steps, and four operations on
places. -/
def place (n : Nat) : Nat := 42 + 4 * n.log2

/-- The pass stands at the number `c`, which comes after `D`, and has to go along `R`. -/
theorem pass_spec (n : Nat) (S : List Nat) : ∀ (R D : List Nat) (c t : Nat),
    D.length + 1 + R.length ≤ n → c < 2 → Small R →
    Calls program 1 [.vec 0, .int (D.length + 1 : Nat), .int (D.length + 1 + R.length : Nat)]
      ⟨[nums (D ++ c :: (R ++ S))], t⟩ fun _ s =>
      s.heap = [nums (D ++ carry c R ++ S)] ∧ s.steps ≤ t + R.length * place n + n.log2 + 5 := by
  intro R
  induction R with
  | nil =>
    intro D c t hn _ _
    simp only [List.length_nil] at hn
    have he : shorter (D.length + 1 : Nat) (D.length + 1 : Nat) ≤ n.log2 := shorter_log (by omega)
    enter
    simp [carry] at he ⊢; omega
  | cons y R ih =>
    intro D c t hn hc hR
    simp only [List.length_cons] at hn
    have hy : y < 2 := hR y (by simp)
    have hR' : Small R := fun a ha => hR a (by simp [ha])
    have h0 : (nums (D ++ c :: y :: (R ++ S)))[D.length]? = some (.int c) := by simp [nums]
    have h1 : (nums (D ++ c :: y :: (R ++ S)))[D.length + 1]? = some (.int y) := by simp [nums]
    have h2 : shorter y c ≤ 0 := shorter_le (by omega)
    have h3 : longest (D.length + 1 : Nat) 1 D.length ≤ n.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h4 : longest (D.length + 1 : Nat) 1 (D.length + 2 : Nat) ≤ n.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h5 : shorter (D.length + 1 : Nat) (D.length + (R.length + 2) : Nat) ≤ n.log2 :=
      shorter_log (by omega)
    have hr : (R.length + 1) * place n = R.length * place n + (42 + 4 * n.log2) := Nat.succ_mul ..
    have next (z b t' : Nat) (hb : b < 2) (ht : t' ≤ t + 42 + 4 * n.log2) :
        Calls program 1 [.vec 0, .int (D.length + 2 : Nat), .int (D.length + (R.length + 2) : Nat)]
          ⟨[nums (D ++ z :: b :: (R ++ S))], t'⟩ fun _ s =>
          s.heap = [nums (D ++ (z :: carry b R) ++ S)] ∧
            s.steps ≤ t + ((R.length + 1) * place n + (n.log2 + 5)) := by
      have := ih (D ++ [z]) b t' (by simp; omega) hb hR'
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.cons_append, List.nil_append,
        show D.length + (0 + 1) + 1 + R.length = D.length + (R.length + 2) by omega] at this ⊢
      exact this.mono fun v s ⟨h1, h2⟩ => ⟨h1, by omega⟩
    simp only [List.length_cons, List.cons_append, carry,
      show D.length + 1 + (R.length + 1) = D.length + (R.length + 2) by omega]
    enter [h0, h1]
    rw [ite_eq_left (by omega)]
    split
    · next hyc =>
      refine (swap_spec D c y (R ++ S) _).mono ?_
      rintro _ _ rfl
      step
      exact next y c _ hc (by omega)
    · next hyc => exact next c y _ hy (by omega)

/-- The passes sort `P ++ S`, where `S` is in order and holds no number smaller than one in
`P`. The bound is stated twice over, because the passes together are half of the square. -/
theorem passes_spec (n : Nat) : ∀ (k : Nat) (P S : List Nat) (t : Nat), P.length = k → k ≤ n →
    Small P → S.Pairwise (· ≤ ·) → (∀ a ∈ P, ∀ b ∈ S, a ≤ b) →
    Calls program 2 [.vec 0, .int k] ⟨[nums (P ++ S)], t⟩ fun v s => v = .vec 0 ∧
      ∃ l, s.heap = [nums l] ∧ l.Perm (P ++ S) ∧ l.Pairwise (· ≤ ·) ∧
        2 * s.steps ≤ 2 * t + k * k * place n + 10 := by
  intro k
  induction k with
  | zero =>
    intro P S t hP _ _ hS _
    rw [List.eq_nil_of_length_eq_zero hP]
    enter
    exact ⟨S, by simp, .refl _, hS, by omega⟩
  | succ k ih =>
    intro P S t hP hk hs hS hPS
    obtain ⟨c, R, rfl⟩ := List.exists_cons_of_length_eq_add_one hP
    have hR : R.length = k := by simpa using hP
    obtain ⟨r, m, h1, h2, -, hm⟩ := carry_last c R
    have hp : (r ++ [m]).Perm (c :: R) := h1 ▸ carry_perm c R
    have hmem : ∀ a ∈ r ++ [m], a ∈ c :: R := fun a ha => hp.mem_iff.mp ha
    have h3 : longest (k + 1 : Nat) 1 k ≤ n.log2 := longest_log (by omega) (by omega) (by omega)
    have hd : place n = 42 + 4 * n.log2 := rfl
    have hq := square_succ k (place n)
    have hpass := fun t => pass_spec n S R [] c t (by simp; omega) (hs c (by simp))
      (fun a ha => hs a (by simp [ha]))
    simp only [List.length_nil, List.nil_append, Nat.zero_add, hR, Nat.add_comm 1 k] at hpass
    enter
    refine (hpass _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, h4⟩
    simp only at h4
    step
    rw [h1, List.append_assoc]
    refine (ih r ([m] ++ S) _ (h2.trans hR) (by omega) (fun a ha => hs a (hmem a (by simp [ha])))
      (.cons (hPS m (hmem m (by simp))) hS) ?_).mono fun v s ⟨h5, l, h6, h7, h8, h9⟩ =>
        ⟨h5, l, h6, h7.trans ?_, h8, by omega⟩
    · intro a ha b hb
      rcases List.mem_append.mp hb with hb | hb
      · rw [List.mem_singleton.mp hb]; exact hm a ha
      · exact hPS a (hmem a (by simp [ha])) b hb
    · rw [← List.append_assoc]; exact hp.append_right S

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (x : List Nat) (hx : Small x) : program.Answers (args x) fun d n =>
    Correct x d ∧ 2 * n ≤ x.length * x.length * place x.length + 18 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_nats]
  enter
  have := passes_spec x.length x.length x [] (0 + 4) rfl (Nat.le_refl _) hx .nil (by simp)
  rw [List.append_nil] at this
  refine this.mono fun v s ⟨h1, l, h2, h3, h4, h5⟩ => ⟨.nums l, ?_, ⟨l, rfl, h3, h4⟩, by omega⟩
  rw [h1, h2]
  exact ⟨_, _, rfl, rfl, showsAll_nats _ _⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Fin 2)

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

theorem small (x : List (Fin 2)) : Small (x.map Fin.val) := by
  intro n hn; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hn; exact k.isLt

/-- The program's bound, twice over, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * n * place n + 18 =
    Lists.logsAt [[18, 0, 42], [0, 0, 4]] n (1 * n + 0).log2 := by
  simp only [Lists.logsAt, Lists.polyAt, place, one_mul, add_zero]; ring

/-- The program takes at most 87,917,980 steps on average. -/
theorem certificate : Certified problem program 87917980 1 :=
  sizedBy.certify_logs 2 [[18, 0, 42], [0, 0, 4]] 1 0 11 (by decide +kernel) (by decide +kernel)
    trivial
    (fun x => (spec _ (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (List.map Fin.val x).length = size x from List.length_map _, bound] at h2
      exact h2⟩)
    (by decide +kernel)

end Submission
