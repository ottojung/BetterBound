import BetterBound.Entry
import BetterBound.Problems.Reach.Reference

/-!
# Problem `reach`: can you drive from the first town to the last?

* **Distribution:** maps have 16 towns on average: v towns have probability
  (1/16) · (15/16)^(v − 1). For each pair of towns there is a road from the first to the
  second with probability 1/8, all independently.
* **Reference program:** marks the towns that can be reached, following every road v times
  (`Reach/Reference.lean`).
-/

namespace BetterBound.Problems.Reach

/-- A map of n + 1 towns: a number from 0 to 7 for each pair of towns. -/
abbrev Map (n : ℕ) := List.Vector (Fin 8) ((n + 1) * (n + 1))

/-- There is a road where the number is 0, so for one pair in eight. -/
def roadsOf {n : ℕ} (m : Map n) : Roads :=
  ((List.finRange ((n + 1) * (n + 1))).filter fun k => m.get k = 0).map
    fun k => (k.val / (n + 1), k.val % (n + 1))

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ n, Map n
  args x := args (x.1 + 1) (roadsOf x.2)
  Correct x := Correct (x.1 + 1) (roadsOf x.2)
  dist := Sized.geomUniform Map 15

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 15 := sizedBy_sized Map 15

theorem roads_in {n : ℕ} (m : Map n) : ∀ r ∈ roadsOf m, r.1 < n + 1 ∧ r.2 < n + 1 := by
  intro r hr
  simp only [roadsOf, List.mem_map] at hr
  obtain ⟨k, -, rfl⟩ := hr
  exact ⟨Nat.div_lt_of_lt_mul k.isLt, Nat.mod_lt _ (by omega)⟩

theorem roads_length {n : ℕ} (m : Map n) : (roadsOf m).length ≤ (n + 1) * (n + 1) := by
  rw [roadsOf, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- The program's bound in the number of towns alone. -/
theorem bound (v m : ℕ) (hm : m ≤ v * v) : v * perRound v m + v + v.log2 + 16 ≤
    Lists.polyAt [16, 20, 0, 29] v + Lists.polyAt [1, 3, 0, 4] v * v.log2 := by
  have hl : m.log2 ≤ 2 * v.log2 + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp
    · refine Nat.le_of_lt_succ ((Nat.log2_lt h0.ne').mpr (lt_of_le_of_lt hm ?_))
      have h : v < 2 ^ (v.log2 + 1) := Nat.lt_log2_self
      calc v * v < 2 ^ (v.log2 + 1) * 2 ^ (v.log2 + 1) := Nat.mul_lt_mul'' h h
        _ = _ := by rw [← pow_add]; congr 1; ring
  calc _ ≤ v * ((v * v) * (27 + 2 * (2 * v.log2 + 1)) + 18 + (2 * v.log2 + 1) + v.log2) +
        v + v.log2 + 16 := by simp only [perRound, perRoad]; gcongr
    _ = _ := by simp only [Lists.polyAt]; ring

/-- The reference program takes at most 1,380,064 steps on average. -/
theorem reference_certified : Certified problem reference 1380064 1 :=
  sizedBy.certify (Lists.succP [16, 20, 0, 29]) (Lists.succP [1, 3, 0, 4]) 1 1 6
    (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec _ _ (by omega) (roads_in x.2)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [Lists.polyAt_succP, Lists.polyAt_succP, one_mul]
      exact le_trans h2 (bound _ _ (roads_length x.2))⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "reach"
  title := "Can you drive from the first town to the last?"
  summary := "A map has towns 0, 1, ..., v - 1 and one-way roads between them. The program \
    takes v and a vector of roads. Each road is a vector of two towns: the one it starts in \
    and the one it ends in. The program returns #t if you can drive from town 0 to town \
    v - 1, and #f otherwise. Maps have 16 towns on average: v towns have probability \
    (1/16) * (15/16)^(v - 1). For each two towns a and b, equal or not, there is a road from \
    a to b with probability 1/8, all independently."
  budget := 2000000
  sample := [.int 3, .vec [.nums [0, 1], .nums [1, 2]]]

end BetterBound.Problems.Reach
