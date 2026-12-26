import BetterBound.Rules
/-!
# Inputs and answers

Every input is a list of values, one for each parameter of the program, and
every answer is one value: numbers, `#t`, `#f`, and vectors of values.
-/
namespace BetterBound

/-- A value written out in full: `(vector 1 #t (vector))`. -/
inductive Data where
  | int (n : Int)
  | bool (b : Bool)
  | vec (ds : List Data)

abbrev Heap := List (List Val)

mutual
/-- Put a value into the heap, its parts first. -/
def Data.put : Data → Heap → Val × Heap
  | .int n, h => (.int n, h)
  | .bool b, h => (.bool b, h)
  | .vec ds, h => let r := putAll ds h; (.vec r.2.length, r.2 ++ [r.1])
def putAll : List Data → Heap → List Val × Heap
  | [], h => ([], h)
  | d :: ds, h => let r := d.put h; let r' := putAll ds r.2; (r.1 :: r'.1, r'.2)
end

mutual
/-- In the heap `h`, the value `v` is `d`. -/
def Shows (h : Heap) (v : Val) : Data → Prop
  | .int n => v = .int n
  | .bool b => v = .bool b
  | .vec ds => ∃ id cells, v = .vec id ∧ h[id]? = some cells ∧ ShowsAll h cells ds
def ShowsAll (h : Heap) (vs : List Val) : List Data → Prop
  | [] => vs = []
  | d :: ds => ∃ v vs', vs = v :: vs' ∧ Shows h v d ∧ ShowsAll h vs' ds
end

mutual
theorem Shows.append {h : Heap} (h' : Heap) : ∀ {d v}, Shows h v d → Shows (h ++ h') v d
  | .int _, _, hs => by simpa only [Shows] using hs
  | .bool _, _, hs => by simpa only [Shows] using hs
  | .vec ds, _, hs => by
    simp only [Shows] at hs ⊢
    obtain ⟨id, cells, h1, h2, h3⟩ := hs
    exact ⟨id, cells, h1, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1, h2],
      ShowsAll.append h' h3⟩
theorem ShowsAll.append {h : Heap} (h' : Heap) : ∀ {ds vs}, ShowsAll h vs ds →
    ShowsAll (h ++ h') vs ds
  | [], _, hs => by simpa only [ShowsAll] using hs
  | _ :: _, _, hs => by
    simp only [ShowsAll] at hs ⊢
    obtain ⟨v, vs', h1, h2, h3⟩ := hs
    exact ⟨v, vs', h1, h2.append h', ShowsAll.append h' h3⟩
end

mutual
/-- `put` adds to the heap, and the value it gives is the one that was put there. -/
theorem Data.put_spec : ∀ (d : Data) (h : Heap),
    (∃ h', (d.put h).2 = h ++ h') ∧ Shows (d.put h).2 (d.put h).1 d
  | .int _, h => by simp [Data.put, Shows]
  | .bool _, h => by simp [Data.put, Shows]
  | .vec ds, h => by
    obtain ⟨⟨h', e⟩, hs⟩ := putAll_spec ds h
    refine ⟨⟨h' ++ [(putAll ds h).1], by simp [Data.put, e]⟩, ?_⟩
    simp only [Data.put, Shows]
    exact ⟨_, (putAll ds h).1, rfl, by simp, hs.append _⟩
theorem putAll_spec : ∀ (ds : List Data) (h : Heap),
    (∃ h', (putAll ds h).2 = h ++ h') ∧ ShowsAll (putAll ds h).2 (putAll ds h).1 ds
  | [], h => by simp [putAll, ShowsAll]
  | d :: ds, h => by
    obtain ⟨⟨h1, e1⟩, s1⟩ := d.put_spec h
    obtain ⟨⟨h2, e2⟩, s2⟩ := putAll_spec ds (d.put h).2
    refine ⟨⟨h1 ++ h2, by simp only [putAll]; rw [e2, e1, List.append_assoc]⟩, ?_⟩
    simp only [putAll, ShowsAll]
    exact ⟨_, _, rfl, by rw [e2]; exact s1.append _, s2⟩
end

/-- The program, given `args`, stops without an error, and its answer and the
number of its steps are as `Q` says. -/
def Program.Answers (p : Program) (args : List Data) (Q : Data → Nat → Prop) : Prop :=
  let r := putAll args []
  Calls p (p.length - 1) r.1 ⟨r.2, 0⟩ fun v s => ∃ d, Shows s.heap v d ∧ Q d s.steps

/-! ## Vectors of numbers and of `#t` and `#f` -/

/-- A vector of whole numbers. -/
abbrev Data.nums (l : List Nat) : Data := .vec (l.map fun n : Nat => .int n)
/-- A vector of whole numbers that may be negative. -/
abbrev Data.ints (l : List Int) : Data := .vec (l.map .int)
/-- A vector of `#t` and `#f`. -/
abbrev Data.bits (l : List Bool) : Data := .vec (l.map .bool)

/-- `d` answers the question `q`: `#t` if it is so, and `#f` if not. -/
def Data.Says (d : Data) (q : Prop) : Prop := ∃ b, d = .bool b ∧ (b = true ↔ q)

theorem Data.says_bool {b : Bool} {q : Prop} (h : b = true ↔ q) : (Data.bool b).Says q :=
  ⟨b, rfl, h⟩

/-- A question has one answer. -/
theorem Data.Says.unique {d e : Data} {q : Prop} (hd : d.Says q) (he : e.Says q) : d = e := by
  obtain ⟨a, rfl, ha⟩ := hd
  obtain ⟨b, rfl, hb⟩ := he
  rw [Bool.eq_iff_iff.mpr (ha.trans hb.symm)]

@[simp] theorem putAll_ints (l : List Int) (h) : putAll (l.map .int) h = (l.map .int, h) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [putAll, Data.put, ih]
@[simp] theorem putAll_nats (l : List Nat) (h) :
    putAll (l.map fun n : Nat => .int n) h = (l.map fun n : Nat => .int n, h) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [putAll, Data.put, ih]
@[simp] theorem putAll_bools (l : List Bool) (h) : putAll (l.map .bool) h = (l.map .bool, h) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [putAll, Data.put, ih]
theorem showsAll_ints (h) (l : List Int) : ShowsAll h (l.map .int) (l.map .int) := by
  induction l with
  | nil => simp [ShowsAll]
  | cons a l ih => exact ⟨_, _, rfl, rfl, ih⟩
theorem showsAll_nats (h) (l : List Nat) :
    ShowsAll h (l.map fun n : Nat => .int n) (l.map fun n : Nat => .int n) := by
  induction l with
  | nil => simp [ShowsAll]
  | cons a l ih => exact ⟨_, _, rfl, rfl, ih⟩
theorem showsAll_bools (h) (l : List Bool) : ShowsAll h (l.map .bool) (l.map .bool) := by
  induction l with
  | nil => simp [ShowsAll]
  | cons a l ih => exact ⟨_, _, rfl, rfl, ih⟩

theorem ShowsAll.get {h : Heap} {d : Data} : ∀ {ds : List Data} {vs : List Val} {i : Nat},
    ShowsAll h vs ds → ds[i]? = some d → ∃ v, vs[i]? = some v ∧ Shows h v d
  | [], _, _, _, hi => by simp at hi
  | _ :: _, _, i, hs, hi => by
    simp only [ShowsAll] at hs
    obtain ⟨v, vs', rfl, h2, h3⟩ := hs
    cases i with
    | zero => simp at hi; subst hi; exact ⟨v, by simp, h2⟩
    | succ i => simpa using h3.get (by simpa using hi)

theorem ShowsAll.length {h : Heap} : ∀ {ds : List Data} {vs : List Val}, ShowsAll h vs ds →
    vs.length = ds.length
  | [], _, hs => by simp only [ShowsAll] at hs; simp [hs]
  | _ :: _, _, hs => by
    simp only [ShowsAll] at hs; obtain ⟨v, vs', rfl, -, h3⟩ := hs; simp [h3.length]

end BetterBound
