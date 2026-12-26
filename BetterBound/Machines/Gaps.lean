import BetterBound.Machines.LogRam
import BetterBound.Machines.NewNumbers
import BetterBound.Machines.WordRam
/-!
# Where the machines really differ

The copies in `WordRam` and in `Back` lose a factor that grows like the number of digits of the numbers
involved. This file shows a task for each machine where one side really is faster by such a factor.

* Adding `n` pairs of numbers of `w` digits. The word RAM does it in `8 * n + 4` instructions, and each
  program of our language needs at least `n * w` steps if the numbers and the sums are numbers of the
  language and `w` is large enough. `sums_gap` says both about the same numbers.
* Checking `n` marks. Our language does it in `12 * n + 10` steps when they are in a linked list
  (`all_fast`). On the RAM that pays for each digit it costs about `n / 2 * log n` when each mark has a
  cell of its own in the memory, wherever that is (`all_slow`), since each address must be paid for. This
  is about marks in separate cells. A machine that reads its input from a tape, or marks that are packed
  into fewer cells, are another matter.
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

/-- **Both about the same numbers.** For each program of our language there is a `w₀` such that for all
`w` from there on there are `n` pairs of numbers of at most `w` digits that the word RAM, with words of
`w + 1` digits, adds in `8 * n + 4` instructions, while the program takes at least `n * w` steps if all
the sums are in its answer. -/
theorem sums_gap (p : Program) : ∃ w₀, ∀ w n, w₀ ≤ w → 1 ≤ w → 2 * n ≤ 2 ^ w → ∃ x y : List Nat,
    x.length = n ∧ y.length = n ∧
    (∃ m, WordRam.Stops (w+1) WordRam.sums (x.length :: x ++ y) (8 * n + 4) m ∧
      ∀ i a b, x[i]? = some a → y[i]? = some b → m (i + 1) = a + b) ∧
    ∀ T, p.Answers [.nums x, .nums y]
      (fun d t => (∀ (i a b : Nat), x[i]? = some a → y[i]? = some b → d.Has (a + b : Nat)) ∧ t ≤ T) →
      n * w ≤ T := by
  obtain ⟨w₀, h⟩ := sums_slow p
  refine ⟨w₀, fun w n h1 h2 h3 => ?_⟩
  obtain ⟨x, y, hx, hy, hlt, hs⟩ := h w n h1 h3
  have e : 2 ^ (w+1) = 2 * 2 ^ w := Nat.pow_succ'
  have : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by omega) h2
  have hf := WordRam.sums_fast (w+1) x y (by omega) (by omega) fun i a b ha hb => by
    have := hlt a (List.mem_append_left _ (List.mem_of_getElem? ha))
    have := hlt b (List.mem_append_right _ (List.mem_of_getElem? hb)); omega
  exact ⟨x, y, hx, hy, by rw [← hx]; exact hf, hs⟩

/-! ## Checking marks in a linked list -/

/-- Are all marks of the list set? -/
def allMarks : Program := scheme! "
(define (all-marks list)
  (if list
      (if (vector-ref list 0) (all-marks (vector-ref list 1)) #f)
      #t))"

theorem allMarks_valid : allMarks.valid = true := by decide +kernel

/-- **Our language checks a linked list of `n` marks in `12 * n + 10` steps.** -/
theorem all_fast (l : List Bool) : allMarks.Answers [.digits l] fun d n =>
    d = .bool (l.all id) ∧ n ≤ 12 * l.length + 10 := by
  have h : ∀ l : List Bool, Does allMarks 0 [.digits l] (.bool (l.all id)) (12 * l.length + 10) := by
    intro l
    induction l with
    | nil => does; decide
    | cons b l ih =>
      cases b with
      | false => does; simp only [List.length_cons]; omega
      | true => does [ih]; simp only [List.length_cons]; omega
  exact (h l _ _ 0 (putAll_spec [.digits l] []).2).mono fun v s ⟨_, h2, h3⟩ =>
    ⟨_, h2, rfl, by simpa using h3⟩

namespace LogRam

/-- The cells that an instruction names. -/
def Instr.named : Instr → List Nat
  | .const i _ => [i]
  | .add i j k | .sub i j k => [i, j, k]
  | .load i j | .store i j => [i, j]
  | .jump _ j => [j]

/-- What the addresses in a list cost together. -/
def addressCost (l : List Nat) : Nat := (l.map fun a : Nat => len a).sum

theorem write_comm {α : Type} (m : Nat → α) {i a : Nat} (h : a ≠ i) (x y : α) :
    write (write m a y) i x = write (write m i x) a y := by
  funext j; simp only [write_apply]; split <;> split <;> first | rfl | omega

theorem write_ne {α : Type} (m : Nat → α) {j a : Nat} (h : a ≠ j) (y : α) : write m a y j = m j := by
  simp only [write_apply]; rw [ite_eq_right (Ne.symm h)]

/-- The addresses that a run reaches have to be paid for, and it knows nothing about other cells: if one
of them holds something else, the run is the same. -/
theorem visits {R : List Instr} {c d : Config} {t : Nat} (h : Halts (step R) c t d) :
    ∃ S : List Nat, addressCost S ≤ t ∧ ∀ (a : Nat) (y : Int), a ∉ S → a ∉ R.flatMap Instr.named →
      Halts (step R) ⟨c.line, write c.mem a y⟩ t ⟨d.line, write d.mem a y⟩ := by
  have named : ∀ {l : Nat} {i : Instr} {a : Nat}, R[l]? = some i → a ∉ R.flatMap Instr.named →
      a ∉ i.named := fun hi ha h => ha (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hi, h⟩)
  induction h with
  | @stop c h =>
    refine ⟨[], by simp [addressCost], fun a y _ ha => .stop ?_⟩
    unfold step at h ⊢
    dsimp only at h ⊢
    cases hi : R[c.line]? with
    | none => rfl
    | some i =>
      have hn := named hi ha
      rw [hi] at h
      cases i <;> simp only [Instr.named, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn <;>
        simp only [reduceCtorEq] at h
      · split at h
        · next h1 => simp only [write_ne _ hn.2, h1, ite_true]
        · cases h
      · split at h
        · next h1 => simp only [write_ne _ hn.1, h1, ite_true]
        · cases h
  | @step c c' d k t h _ ih =>
    obtain ⟨S, h1, h2⟩ := ih
    unfold step at h
    dsimp only at h
    cases hi : R[c.line]? with
    | none => rw [hi] at h; cases h
    | some i =>
      rw [hi] at h
      cases i with
      | const i z =>
        cases h
        refine ⟨S, by omega, fun a y ha hR => .step ?_ (h2 a y ha hR)⟩
        have hn := named hi hR
        simp only [Instr.named, List.mem_cons, List.not_mem_nil, or_false] at hn
        simp only [step, hi, write_comm _ hn]
      | add i j k | sub i j k =>
        cases h
        refine ⟨S, by omega, fun a y ha hR => .step ?_ (h2 a y ha hR)⟩
        have hn := named hi hR
        simp only [Instr.named, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
        simp only [step, hi, write_comm _ hn.1, write_ne _ hn.2.1, write_ne _ hn.2.2]
      | load i j =>
        dsimp only at h
        split at h
        · cases h
        · next h3 =>
          cases h
          refine ⟨(c.mem j).toNat :: S, ?_, fun a y ha hR => ?_⟩
          · simp only [addressCost, List.map_cons, List.sum_cons] at h1 ⊢
            rw [Int.toNat_of_nonneg (by omega)]; omega
          · have hn := named hi hR
            simp only [Instr.named, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn ha
            refine .step ?_ (h2 a y ha.2 hR)
            simp only [step, hi, write_ne _ hn.2, h3, ite_false, write_ne _ ha.1, write_comm _ hn.1]
      | store i j =>
        dsimp only at h
        split at h
        · cases h
        · next h3 =>
          cases h
          refine ⟨(c.mem i).toNat :: S, ?_, fun a y ha hR => ?_⟩
          · simp only [addressCost, List.map_cons, List.sum_cons] at h1 ⊢
            rw [Int.toNat_of_nonneg (by omega)]; omega
          · have hn := named hi hR
            simp only [Instr.named, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn ha
            refine .step ?_ (h2 a y ha.2 hR)
            simp only [step, hi, write_ne _ hn.1, write_ne _ hn.2, h3, ite_false, write_comm _ ha.1]
      | jump m j =>
        cases h
        refine ⟨S, by omega, fun a y ha hR => .step ?_ (h2 a y ha hR)⟩
        have hn := named hi hR
        simp only [Instr.named, List.mem_cons, List.not_mem_nil, or_false] at hn
        simp only [step, hi, write_ne _ hn]

theorem addressCost_append (a b : List Nat) : addressCost (a ++ b) = addressCost a + addressCost b := by
  simp [addressCost]

theorem addressCost_erase {L : List Nat} {a : Nat} (h : a ∈ L) :
    addressCost L = len a + addressCost (L.erase a) := by
  induction L with
  | nil => cases h
  | cons b L ih =>
    by_cases hb : b = a
    · subst hb; simp [addressCost]
    · have := ih (by simpa [Ne.symm hb] using h)
      rw [List.erase_cons_tail (by simpa using hb)]
      simp only [addressCost, List.map_cons, List.sum_cons] at this ⊢; omega

theorem addressCost_le {l : List Nat} (hd : l.Nodup) : ∀ {L : List Nat}, (∀ a ∈ l, a ∈ L) →
    addressCost l ≤ addressCost L ∧ l.length ≤ L.length := by
  induction l with
  | nil => intro L _; simp [addressCost]
  | cons a l ih =>
    intro L h
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hd
    have h3 := h a (by simp)
    rw [addressCost_erase h3]
    have := ih h2 (L := L.erase a) fun b hb =>
      (List.mem_erase_of_ne (by rintro rfl; exact h1 hb)).mpr (h b (by simp [hb]))
    rw [List.length_erase_of_mem h3] at this
    have := List.length_pos_of_mem h3
    have e : addressCost (a :: l) = len a + addressCost l := by simp [addressCost]
    rw [e, List.length_cons]; omega

/-- Different addresses are long on average. -/
theorem addressCost_ge {l : List Nat} (hd : l.Nodup) : l.length / 2 * l.length.log2 ≤ addressCost l := by
  let h := l.length / 2
  have h1 : (l.filter (· < h)).length ≤ h := by
    have := (addressCost_le (hd.filter (· < h)) (L := List.range h) (by simp)).2
    simpa using this
  have h3 : ∀ (l' : List Nat) (n : Nat), n / 2 = h →
      l'.length * n.log2 ≤ addressCost l' + (l'.filter (· < h)).length * n.log2 := by
    intro l' n hn
    induction l' with
    | nil => simp [addressCost]
    | cons a l' ih =>
      have h4 : ¬ a < h → n.log2 ≤ len a := by
        intro ha
        have := log2_mono (show h ≤ a by omega)
        rw [← hn] at this
        simp only [len, Int.natAbs_natCast]
        by_cases h2 : 2 ≤ n
        · rw [Nat.log2_def n, ite_eq_left h2]; omega
        · rw [Nat.log2_def n, ite_eq_right h2]; omega
      rw [List.length_cons, Nat.succ_mul, List.filter_cons]
      simp only [addressCost, List.map_cons, List.sum_cons] at ih ⊢
      by_cases ha : a < h
      · simp only [ha, decide_true, ite_true, List.length_cons, Nat.succ_mul]; omega
      · have := h4 ha
        simp only [ha, decide_false, Bool.false_eq_true, ite_false]; omega
  have h4 := h3 l l.length rfl
  have h5 := Nat.mul_le_mul_right l.length.log2 h1
  have h6 : l.length * l.length.log2 = (l.length - h) * l.length.log2 + h * l.length.log2 := by
    rw [← Nat.add_mul]; congr 1; omega
  have h7 := Nat.mul_le_mul_right l.length.log2 (show h ≤ l.length - h by omega)
  change h * _ ≤ _
  omega

/-- **The RAM that pays for each digit cannot check `n` marks that fast when they are in cells of their
own.** Let the marks be in `n`
different cells `place 0`, `place 1`, ..., with anything at all in the other cells. Let the program `R`
answer in cell 0: above 0 for the memory `m`, where all marks are set, and not above 0 if one of them
is 0. Then its run on `m` costs at least `n / 2 * log n`, less a number that depends only on `R`. -/
theorem all_slow (R : List Instr) (n : Nat) (place : Nat → Nat) (m : Nat → Int) (l t : Nat)
    (m' : Nat → Int) (hp : ∀ i j, i < n → j < n → place i = place j → i = j)
    (h0 : ∀ i, i < n → place i ≠ 0)
    (h : Halts (step R) ⟨0, m⟩ t ⟨l, m'⟩) (hyes : 0 < m' 0)
    (hno : ∀ i, i < n → ∃ l t m'', Halts (step R) ⟨0, write m (place i) 0⟩ t ⟨l, m''⟩ ∧ ¬ 0 < m'' 0) :
    n / 2 * n.log2 ≤ t + addressCost (R.flatMap Instr.named) := by
  obtain ⟨S, h1, h2⟩ := visits h
  have hd : ((List.range n).map place).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := n))
    intro i j hi hj hij e
    rw [List.mem_range] at hi hj
    have := hp i j hi hj e; omega
  have h3 : ∀ a ∈ (List.range n).map place, a ∈ S ++ R.flatMap Instr.named := by
    intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    refine Classical.byContradiction fun hn => ?_
    simp only [List.mem_append, not_or] at hn
    obtain ⟨l', t', m'', h4, h5⟩ := hno i hi
    have h6 := (Halts.unique h4 (h2 _ 0 hn.1 hn.2)).2
    rw [Config.mk.injEq] at h6
    rw [h6.2, write_ne _ (h0 i hi)] at h5
    exact h5 hyes
  have h4 := (addressCost_le hd h3).1
  have h5 := addressCost_ge hd
  rw [List.length_map, List.length_range] at h5
  rw [addressCost_append] at h4
  omega

end LogRam
end BetterBound.Machines
