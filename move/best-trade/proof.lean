import BetterBound.Problems.BestTrade
import BetterBound.Certify
import BetterBound.Library.Pairs

/-! # The starting program for `best-trade`

It tries every day to buy on, and for each one follows the price to the end, keeping the best
gain so far.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.BestTrade

namespace Submission

def program : Program := scheme_file! "program.scm"

/-! ## Trades on lists -/

/-- The best gain, starting from `best`, of a trade that has gained `gain` before the days `x`. -/
def follow (gain best : Int) : List Int → Int
  | [] => best
  | c :: x => follow (gain + c) (max (gain + c) best) x

/-- The best gain, starting from `best`, of all trades in the days `x`. -/
def bestFrom (best : Int) : List Int → Int
  | [] => best
  | c :: x => bestFrom (follow 0 best (c :: x)) x

theorem le_follow (gain best : Int) (x : List Int) : best ≤ follow gain best x := by
  induction x generalizing gain best with
  | nil => exact Int.le_refl _
  | cons c x ih => have := ih (gain + c) (max (gain + c) best); simp only [follow]; omega

theorem le_bestFrom (best : Int) (x : List Int) : best ≤ bestFrom best x := by
  induction x generalizing best with
  | nil => exact Int.le_refl _
  | cons c x ih => exact Int.le_trans (le_follow ..) (ih _)

/-- No trade gains more. -/
theorem follow_all {gain best : Int} {x : List Int} (h : gain ≤ best) (b c) (hx : x = b ++ c) :
    gain + b.sum ≤ follow gain best x := by
  induction b generalizing gain best x with
  | nil => have := le_follow gain best x; simp only [List.sum_nil]; omega
  | cons d b ih =>
    subst hx
    have := ih (gain := gain + d) (best := max (gain + d) best) (by omega) rfl
    simp only [List.cons_append, follow, List.sum_cons]; omega

theorem bestFrom_all {best : Int} (h : 0 ≤ best) {x : List Int} (a b c) (hx : x = a ++ b ++ c) :
    b.sum ≤ bestFrom best x := by
  induction a generalizing best x with
  | nil =>
    cases x with
    | nil =>
      simp only [List.nil_append, List.nil_eq, List.append_eq_nil_iff] at hx
      simpa [hx.1, bestFrom] using h
    | cons d x =>
      have := follow_all h b c (by simpa using hx)
      have := le_bestFrom (follow 0 best (d :: x)) x
      simp only [bestFrom]; omega
  | cons d a ih =>
    subst hx
    exact ih (Int.le_trans h (le_follow ..)) rfl

/-- Some trade gains this. -/
theorem follow_made (gain best : Int) (x : List Int) :
    follow gain best x = best ∨ ∃ b c, x = b ++ c ∧ gain + b.sum = follow gain best x := by
  induction x generalizing gain best with
  | nil => exact .inl rfl
  | cons d x ih =>
    rcases ih (gain + d) (max (gain + d) best) with h | ⟨b, c, rfl, h⟩
    · simp only [follow, h]
      by_cases hd : gain + d ≤ best
      · exact .inl (by omega)
      · exact .inr ⟨[d], x, rfl, by simp only [List.sum_cons, List.sum_nil]; omega⟩
    · exact .inr ⟨d :: b, c, rfl, by simp only [follow, ← h, List.sum_cons]; omega⟩

theorem bestFrom_made (best : Int) (x : List Int) :
    bestFrom best x = best ∨ ∃ a b c, x = a ++ b ++ c ∧ b.sum = bestFrom best x := by
  induction x generalizing best with
  | nil => exact .inl rfl
  | cons d x ih =>
    rcases ih (follow 0 best (d :: x)) with h | ⟨a, b, c, h1, h⟩
    · simp only [bestFrom, h]
      rcases follow_made 0 best (d :: x) with h | ⟨b, c, h1, h⟩
      · exact .inl h
      · exact .inr ⟨[], b, c, h1, by omega⟩
    · exact .inr ⟨d :: a, b, c, by rw [h1]; rfl, h⟩

theorem bestFrom_best (x : List Int) : Best x (bestFrom 0 x) := by
  refine ⟨?_, bestFrom_all (Int.le_refl 0)⟩
  rcases bestFrom_made 0 x with h | h
  · exact ⟨[], [], x, rfl, h.symm⟩
  · exact h

/-! ## The program does that -/

/-- Changes of at most 1. -/
def Small (x : List Int) : Prop := ∀ c ∈ x, c.natAbs ≤ 1

theorem larger_spec (n : Nat) (a b : Int) (hb : b.natAbs ≤ n) (h : Heap) (t : Nat) :
    Calls program 0 [.int a, .int b] ⟨h, t⟩ fun v s =>
      v = .int (max a b) ∧ s.heap = h ∧ s.steps ≤ t + n.log2 + 6 := by
  have hc : shorter a b ≤ n.log2 := shorter_log (.inr hb)
  enter
  split
  · next h => rw [Int.max_eq_right (by omega)]; exact ⟨rfl, by omega⟩
  · next h => rw [Int.max_eq_left (by omega)]; exact ⟨rfl, by omega⟩

/-- What following a price for one day costs, in a list of `n` days: 27 steps, and four
operations on numbers up to `n`. -/
def dayCost (n : Nat) : Nat := 27 + 4 * n.log2

theorem follow_spec (x : List Int) (hx : Small x) (k i t : Nat) (gain best : Int)
    (hk : i + k = x.length) (hg : gain.natAbs ≤ i) (h0 : 0 ≤ best) (hb : best.natAbs ≤ x.length) :
    Calls program 1 [.vec 0, .int i, .int gain, .int best] ⟨[x.map .int], t⟩ fun v s =>
      v = .int (follow gain best (x.drop i)) ∧ s.heap = [x.map .int] ∧
        (follow gain best (x.drop i)).natAbs ≤ x.length ∧
        s.steps ≤ t + k * dayCost x.length + x.length.log2 + 8 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i gain best t with
  | zero =>
    enter
    simp [show i = x.length by omega, follow] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have hd := hx x[i] (List.getElem_mem hi)
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have h2 : longest gain x[i] (gain + x[i]) ≤ x.length.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have hr : (k + 1) * dayCost x.length = k * dayCost x.length + (27 + 4 * x.length.log2) :=
      Nat.succ_mul ..
    have hc : (x.map Val.int)[i]? = some (.int x[i]) := by simp [hi]
    enter [hc]
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi, follow]
    refine (larger_spec x.length (gain + x[i]) best hb _ _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h3⟩
    simp only at h3
    step
    exact (ih (i + 1) _ _ _ (by omega) (by omega) (by omega) (by omega) (shorter_log (by omega))).mono
      fun v s ⟨h4, h5, h6, h7⟩ => ⟨h4, h5, h6, by omega⟩

/-- What a day to buy on costs beside its trades, twice over. -/
def extra (n : Nat) : Nat := 73 + 10 * n.log2

/-- The bound is stated twice over, because the trades are half of the square. -/
theorem try_spec (x : List Int) (hx : Small x) (k i t : Nat) (best : Int)
    (hk : i + k = x.length) (h0 : 0 ≤ best) (hb : best.natAbs ≤ x.length) :
    Calls program 2 [.vec 0, .int i, .int best] ⟨[x.map .int], t⟩ fun v s =>
      v = .int (bestFrom best (x.drop i)) ∧ 2 * s.steps ≤
        2 * t + k * k * dayCost x.length + k * extra x.length + 2 * x.length.log2 + 16 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i best t with
  | zero =>
    enter
    simp [show i = x.length by omega, bestFrom] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hp : (k + 1) * dayCost x.length = k * dayCost x.length + dayCost x.length := Nat.succ_mul ..
    have hd : dayCost x.length = 27 + 4 * x.length.log2 := rfl
    have hr : (k + 1) * extra x.length = k * extra x.length + (73 + 10 * x.length.log2) :=
      Nat.succ_mul ..
    have hq := square_succ k (dayCost x.length)
    enter
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi, bestFrom,
      ← List.drop_eq_getElem_cons hi]
    refine (follow_spec x hx (k + 1) i _ 0 best (by omega) (by simp) h0 hb).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h2, h3⟩
    simp only at h3
    step
    exact (ih (i + 1) _ _ (by omega) (Int.le_trans h0 (le_follow ..)) h2 (shorter_log (by omega))).mono
      fun v s ⟨h4, h5⟩ => ⟨h4, by omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (x : List Int) (hx : Small x) : program.Answers (args x) fun d n =>
    Correct x d ∧ 2 * n ≤
      x.length * x.length * dayCost x.length + x.length * extra x.length + 2 * x.length.log2 + 18 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_ints]
  enter
  exact (try_spec x hx x.length 0 _ 0 (by omega) (Int.le_refl 0) (by simp)).mono fun v s ⟨h1, h2⟩ =>
    ⟨.int _, h1, ⟨_, rfl, bestFrom_best x⟩, by omega⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Bool)

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

theorem small (x : List Bool) : Small (changes x) := by
  intro c hc; obtain ⟨up, -, rfl⟩ := List.mem_map.mp hc; cases up <;> decide

/-- The program's bound, twice over, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * n * dayCost n + n * extra n + 2 * n.log2 + 18 =
    Lists.logsAt [[18, 73, 27], [2, 10, 4]] n (1 * n + 0).log2 := by
  simp only [Lists.logsAt, Lists.polyAt, dayCost, extra, one_mul, add_zero]; ring

/-- The program takes at most 73,001,876 steps on average. -/
theorem certificate : Certified problem program 73001876 1 :=
  sizedBy.certify_logs 2 [[18, 73, 27], [2, 10, 4]] 1 0 11 (by decide +kernel) (by decide +kernel)
    trivial
    (fun x => (spec _ (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (changes x).length = size x from List.length_map _, bound] at h2
      exact h2⟩)
    (by decide +kernel)

end Submission
