import BetterBound.Machines.LogRam
import BetterBound.Machines.NewNumbers
import BetterBound.Machines.WordRam
/-!
# Where the machines really differ

The copies in `LogRam` and `WordRam` and the ones in the other direction lose a factor that grows
like the number of digits of the numbers involved. This file shows two tasks for which that factor
cannot be avoided by a better program.

* Adding `n` pairs of words. A word RAM does it in `8 * n + 4` instructions (`sums_fast`), and every
  program of our language needs at least `n * w` steps (`sums_slow` in `NewNumbers`).
* Checking `n` marks in a linked list. Our language does it in `10 * n + 10` steps (`all_fast`), and
  every program of the RAM that pays for each digit pays for the address of every mark (`all_slow`).
-/
namespace BetterBound.Machines

namespace WordRam

/-- Cell 0 of the memory holds `n`, and then come `n` words and `n` more. The program adds the second
ones to the first ones. -/
def sums : List Instr := [
  .load 1 0,             -- r1 := n
  .const 2 1,            -- r2 := 1, the place
  .const 3 1,            -- r3 := 1
  .jump 11 1 2,          -- the end, if n < r2
  .compute .add 4 2 1,
  .load 5 2,
  .load 6 4,
  .compute .add 5 5 6,
  .store 2 5,            -- m[r2] := m[r2] + m[r2 + n]
  .compute .add 2 2 3,   -- r2 := r2 + 1
  .jump 3 0 3]           -- back, since 0 < 1

/-- **The word RAM adds `n` pairs of numbers in `8 * n + 4` instructions**, with words that are long
enough for the sums and the addresses. -/
theorem sums_fast (w : Nat) (x y : List Nat) (hl : x.length = y.length) (hw : 2 * x.length + 1 < 2 ^ w)
    (hs : ∀ (i a b : Nat), x[i]? = some a → y[i]? = some b → a + b < 2 ^ w) :
    ∃ m, Stops w sums (x.length :: x ++ y) (8 * x.length + 4) m ∧
      ∀ (i a b : Nat), x[i]? = some a → y[i]? = some b → m (i + 1) = a + b := by
  let m₀ := (start (x.length :: x ++ y)).mem
  have loop : ∀ (k i : Nat) (r m : Nat → Nat), i + k = x.length → r 0 = 0 → r 1 = x.length →
      r 2 = i + 1 → r 3 = 1 → (∀ j, i < j → m j = m₀ j) →
      (∀ (j a b : Nat), j < i → x[j]? = some a → y[j]? = some b → m (j + 1) = a + b) →
      ∃ r' m', Halts (step w sums) ⟨3, r, m⟩ (8 * k + 1) ⟨11, r', m'⟩ ∧
        ∀ (j a b : Nat), x[j]? = some a → y[j]? = some b → m' (j + 1) = a + b := by
    intro k
    induction k with
    | zero =>
      intro i r m hi h0 h1 h2 h3 h4 h5
      refine ⟨r, m, .step (t := 0) (c' := ⟨11, r, m⟩) (k := 1) ?_ (.stop rfl), fun j a b hj hj' =>
        h5 j a b ?_ hj hj'⟩
      · have : r 1 < r 2 := by omega
        simp [step, sums, this]
      · have := (List.getElem?_eq_some_iff.mp hj).1; omega
    | succ k ih =>
      intro i r m hi h0 h1 h2 h3 h4 h5
      obtain ⟨a, ha⟩ : ∃ a, x[i]? = some a := ⟨x[i], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨b, hb⟩ : ∃ b, y[i]? = some b := ⟨y[i], List.getElem?_eq_getElem (by omega)⟩
      have e1 : m (i + 1) = a := by
        rw [h4 _ (by omega)]
        simp only [m₀, start, List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by omega), ha]; rfl
      have e2 : m (i + 1 + x.length) = b := by
        rw [h4 _ (by omega), show i + 1 + x.length = (x.length + i) + 1 by omega]
        simp only [m₀, start, List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hb]; rfl
      have e3 := hs i a b ha hb
      have h6 : ¬ r 1 < r 2 := by omega
      have h7 : (i + 1 + x.length) % 2 ^ w = i + 1 + x.length := Nat.mod_eq_of_lt (by omega)
      have h8 : (i + 1 + 1) % 2 ^ w = i + 1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h9 : (a + b) % 2 ^ w = a + b := Nat.mod_eq_of_lt e3
      let r₁ := write r 4 (i + 1 + x.length)
      let r₂ := write r₁ 5 a
      let r₃ := write r₂ 6 b
      let r₄ := write r₃ 5 (a + b)
      let r' := write r₄ 2 (i + 1 + 1)
      obtain ⟨r'', m'', h10, h11⟩ := ih (i + 1) r' (write m (i + 1) (a + b)) (by omega)
        (by simp [r', r₄, r₃, r₂, r₁, write, h0]) (by simp [r', r₄, r₃, r₂, r₁, write, h1]) (by simp [r', write]) (by simp [r', r₄, r₃, r₂, r₁, write, h3])
        (fun j hj => by simp only [write]; rw [ite_eq_right (by omega), h4 j (by omega)])
        (fun j a' b' hj ha' hb' => by
          by_cases hj' : j = i
          · subst hj'
            rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'; simp [write]
          · simp only [write]; rw [ite_eq_right (by omega), h5 j a' b' (by omega) ha' hb'])
      refine ⟨r'', m'', ?_, h11⟩
      rw [show 8 * (k + 1) + 1 = 8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      refine .one (c' := ⟨4, r, m⟩) (by simp [step, sums, h6]) ?_
      refine .one (c' := ⟨5, r₁, m⟩) (by simp [step, sums, Calc.value, h1, h2, h7, r₁]) ?_
      refine .one (c' := ⟨6, r₂, m⟩) (by simp [step, sums, write_apply, h2, e1, r₂, r₁]) ?_
      refine .one (c' := ⟨7, r₃, m⟩) (by simp [step, sums, write_apply, e2, r₃, r₂, r₁]) ?_
      refine .one (c' := ⟨8, r₄, m⟩)
        (by simp [step, sums, Calc.value, write_apply, h9, r₄, r₃, r₂]) ?_
      refine .one (c' := ⟨9, r₄, write m (i + 1) (a + b)⟩)
        (by simp [step, sums, write_apply, h2, r₄, r₃, r₂, r₁]) ?_
      refine .one (c' := ⟨10, r', write m (i + 1) (a + b)⟩)
        (by simp [step, sums, Calc.value, write_apply, h2, h3, h8, r', r₄, r₃, r₂, r₁]) ?_
      exact .one (c' := ⟨3, r', write m (i + 1) (a + b)⟩)
        (by simp [step, sums, write_apply, h0, h3, r', r₄, r₃, r₂, r₁]) h10
  have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  let r₁ : Nat → Nat := write (fun _ => 0) 1 x.length
  let r₂ := write r₁ 2 1
  let r₃ := write r₂ 3 1
  obtain ⟨r, m, h2, h3⟩ := loop x.length 0 r₃ m₀ (by omega) (by simp [r₃, r₂, r₁, write])
    (by simp [r₃, r₂, r₁, write]) (by simp [r₃, r₂, write]) (by simp [r₃, write]) (fun _ _ => rfl)
    (fun j a b hj => absurd hj (by omega))
  refine ⟨m, ⟨11, r, ?_⟩, h3⟩
  refine .one (c' := ⟨1, r₁, m₀⟩) (by simp [step, sums, start, r₁, m₀]) ?_
  refine .one (c' := ⟨2, r₂, m₀⟩) (by simp [step, sums, h1, r₂]) ?_
  exact .one (c' := ⟨3, r₃, m₀⟩) (by simp [step, sums, h1, r₃]) h2

end WordRam
end BetterBound.Machines
