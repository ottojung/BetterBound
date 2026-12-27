import BetterBound.Data
import BetterBound.Scheme
/-!
# A proof that goes through all inputs

Where a problem has only a few inputs, such as the 512 boards of `three-in-a-row`, a proof can have
Lean's kernel run the program on each of them. A `Listing` numbers the inputs and says what is right
for each. If `l.Covers problem` is proved, then `Listing.Covers.certify` makes a certificate of the
runs. For the program `p`, `#eval l.total p l.count` is the number of steps on all inputs together.

A run stops when it goes `Listing.depth` deep, so a program that never ends fails. This file uses
only Lean's core library.
-/
namespace BetterBound

/-- All of a problem's inputs, each with its one right answer. -/
structure Listing where
  /-- How many inputs there are. They are numbered from 0. -/
  count : Nat
  args : Nat → List Data
  answer : Nat → Data

mutual
/-- Whether the value `v` in the heap `h` is `d`. -/
def isShown (h : Heap) (v : Val) : Data → Bool
  | .int n => match v with | .int m => m = n | _ => false
  | .bool b => match v with | .bool c => c = b | _ => false
  | .vec ds => match v with
    | .vec id => match h[id]? with | some cells => areShown h cells ds | none => false
    | _ => false
def areShown (h : Heap) : List Val → List Data → Bool
  | [], [] => true
  | v :: vs, d :: ds => isShown h v d && areShown h vs ds
  | _, _ => false
end

mutual
theorem shows_of_isShown {h : Heap} : ∀ {d v}, isShown h v d = true → Shows h v d
  | .int n, v, hs => by cases v <;> simp_all [isShown, Shows]
  | .bool b, v, hs => by cases v <;> simp_all [isShown, Shows]
  | .vec ds, v, hs => by
    cases v with
    | int | bool => simp [isShown] at hs
    | vec id =>
      simp only [isShown] at hs
      split at hs
      · next cells hc => exact ⟨id, cells, rfl, hc, showsAll_of_areShown hs⟩
      · cases hs
theorem showsAll_of_areShown {h : Heap} : ∀ {ds vs}, areShown h vs ds = true → ShowsAll h vs ds
  | [], vs, hs => by cases vs <;> simp_all [areShown, ShowsAll]
  | d :: ds, vs, hs => by
    cases vs with
    | nil => simp [areShown] at hs
    | cons v vs =>
      simp only [areShown, Bool.and_eq_true] at hs
      exact ⟨v, vs, rfl, shows_of_isShown hs.1, showsAll_of_areShown hs.2⟩
end

namespace Listing

/-- How deep a run may go. -/
def depth : Nat := 1000000

/-- The steps `p` takes on input `i`, if it gives the right answer. -/
def steps (l : Listing) (p : Program) (i : Nat) : Option Nat :=
  let r := putAll (l.args i) []
  match p[p.length - 1]? with
  | none => none
  | some g => if r.1.length = g.params.length then
      match eval p depth r.1 g.body ⟨r.2, 0⟩ with
      | some (v, s) => if isShown s.heap v (l.answer i) then some s.steps else none
      | none => none
    else none

/-- The steps on the first `k` inputs together, if every answer is right. -/
def total (l : Listing) (p : Program) : Nat → Option Nat
  | 0 => some 0
  | k + 1 => match l.total p k, l.steps p k with
    | some a, some b => some (a + b)
    | _, _ => none

/-- Whether `p` answers every input right, in at most `num / den` steps on average. -/
def passes (l : Listing) (p : Program) (num den : Nat) : Bool :=
  match l.total p l.count with
  | some sum => 0 < den && sum * den ≤ num * l.count
  | none => false

theorem steps_spec {l : Listing} {p : Program} {i n : Nat} (h : l.steps p i = some n) :
    p.Answers (l.args i) fun d k => d = l.answer i ∧ k = n := by
  unfold steps at h
  split at h
  · cases h
  next g hg =>
  dsimp only at h
  split at h
  next hl =>
    split at h
    next v s he =>
      split at h
      · next hs =>
        cases h
        exact ⟨g, hg, hl, _, v, s, he, _, shows_of_isShown hs, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem total_spec {l : Listing} {p : Program} : ∀ {k a : Nat}, l.total p k = some a →
    ∃ cost : Nat → Nat, (∀ i, i < k → l.steps p i = some (cost i)) ∧ ((List.range k).map cost).sum = a
  | 0, a, h => ⟨fun _ => 0, by omega, by simpa [total] using h⟩
  | k + 1, a, h => by
    simp only [total] at h
    split at h
    · next a b ha hb =>
      cases h
      obtain ⟨cost, h1, h2⟩ := total_spec ha
      refine ⟨fun i => if i = k then b else cost i, fun i hi => ?_, ?_⟩
      · by_cases e : i = k
        · simp [e, hb]
        · simpa [e] using h1 i (by omega)
      · rw [List.range_succ, List.map_append, List.sum_append, ← h2]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true, Nat.add_zero]
        congr 2
        exact List.map_congr_left fun i hi => by
          have := List.mem_range.mp hi; rw [ite_eq_right (by omega)]
    · cases h

theorem passes_spec {l : Listing} {p : Program} {num den : Nat} (h : l.passes p num den = true) :
    0 < den ∧ ∃ cost : Nat → Nat, ((List.range l.count).map cost).sum * den ≤ num * l.count ∧
      ∀ i, i < l.count → p.Answers (l.args i) fun d k => d = l.answer i ∧ k = cost i := by
  unfold passes at h
  split at h
  · next sum hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨cost, h1, h2⟩ := total_spec hs
    exact ⟨h.1, cost, by rw [h2]; exact h.2, fun i hi => steps_spec (h1 i hi)⟩
  · cases h

end Listing
end BetterBound
