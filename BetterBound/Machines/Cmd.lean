import BetterBound.Machines.Halts
import BetterBound.Machines.LogRam
import BetterBound.Machines.WordRam
/-!
# A small language that both RAMs understand

`Cmd` has registers, a memory, tests and loops, and only instructions that the word RAM and the RAM
that pays for each digit have in common. `Ex B c s t s'` says that the command `c` turns the store `s`
into `s'` in `t` instructions, and that no number on the way is larger than `B`.

Commands become programs of a RAM in the usual way, with jumps. This is proved once for a `Target`,
and both RAMs are such targets.
-/
namespace BetterBound.Machines

inductive Cmd where
  | skip
  /-- `r i := c` -/
  | const (i c : Nat)
  /-- `r i := r j + r k` -/
  | add (i j k : Nat)
  /-- `r i := r j - r k`, only used if this is not below 0 -/
  | sub (i j k : Nat)
  /-- `r i := m (r j)` -/
  | load (i j : Nat)
  /-- `m (r i) := r j` -/
  | store (i j : Nat)
  | seq (a b : Cmd)
  /-- `if r i < r j then a else b` -/
  | ifLess (i j : Nat) (a b : Cmd)
  /-- `while r i < r j do a` -/
  | while (i j : Nat) (a : Cmd)

structure Store where
  reg : Nat → Nat
  mem : Nat → Nat

/-- A run of a command. Registers 0 and 1 always hold 0 and 1, and register 2 is not used. The memory
starts at the address `lo`. -/
inductive Ex (lo B : Nat) : Cmd → Store → Nat → Store → Prop
  | skip {s} : Ex lo B .skip s 0 s
  | const {s i c} : 3 ≤ i → c ≤ B → Ex lo B (.const i c) s 1 ⟨write s.reg i c, s.mem⟩
  | add {s i j k} : 3 ≤ i → s.reg j + s.reg k ≤ B →
      Ex lo B (.add i j k) s 1 ⟨write s.reg i (s.reg j + s.reg k), s.mem⟩
  | sub {s i j k} : 3 ≤ i → s.reg k ≤ s.reg j →
      Ex lo B (.sub i j k) s 1 ⟨write s.reg i (s.reg j - s.reg k), s.mem⟩
  | load {s i j} : 3 ≤ i → lo ≤ s.reg j → Ex lo B (.load i j) s 1 ⟨write s.reg i (s.mem (s.reg j)), s.mem⟩
  | store {s i j} : lo ≤ s.reg i → Ex lo B (.store i j) s 1 ⟨s.reg, write s.mem (s.reg i) (s.reg j)⟩
  | seq {a b s s' s'' t t'} : Ex lo B a s t s' → Ex lo B b s' t' s'' → Ex lo B (.seq a b) s (t + t') s''
  | yes {i j a b s s' t} : s.reg i < s.reg j → Ex lo B a s t s' → Ex lo B (.ifLess i j a b) s (t + 1) s'
  | no {i j a b s s' t} : ¬ s.reg i < s.reg j → Ex lo B b s t s' → Ex lo B (.ifLess i j a b) s (t + 1) s'
  | stop {i j a s} : ¬ s.reg i < s.reg j → Ex lo B (.while i j a) s 1 s
  | loop {i j a s s' s'' t t'} : s.reg i < s.reg j → Ex lo B a s t s' →
      Ex lo B (.while i j a) s' t' s'' → Ex lo B (.while i j a) s (t + t' + 1) s''

theorem Ex.mono {lo B B' : Nat} (h : B ≤ B') {c s t s'} (he : Ex lo B c s t s') : Ex lo B' c s t s' := by
  induction he with
  | skip => exact .skip
  | const h1 h2 => exact .const h1 (by omega)
  | add h1 h2 => exact .add h1 (by omega)
  | sub h1 h2 => exact .sub h1 h2
  | load h1 h2 => exact .load h1 h2
  | store h1 => exact .store h1
  | seq _ _ h1 h2 => exact .seq h1 h2
  | yes h1 _ h2 => exact .yes h1 h2
  | no h1 _ h2 => exact .no h1 h2
  | stop h1 => exact .stop h1
  | loop h1 _ _ h2 h3 => exact .loop h1 h2 h3

/-- The registers that a command names are below `lo`, and none is register 2. -/
def Cmd.Fine (lo : Nat) : Cmd → Prop
  | .skip => True
  | .const i _ => Ok i
  | .add i j k | .sub i j k => Ok i ∧ Ok j ∧ Ok k
  | .load i j | .store i j => Ok i ∧ Ok j
  | .seq a b => a.Fine lo ∧ b.Fine lo
  | .ifLess i j a b => Ok i ∧ Ok j ∧ a.Fine lo ∧ b.Fine lo
  | .while i j a => Ok i ∧ Ok j ∧ a.Fine lo
where Ok (i : Nat) : Prop := i < lo ∧ i ≠ 2

/-- All registers and all cells hold numbers up to `B`, and registers 0 and 1 hold 0 and 1. -/
structure Small (B : Nat) (s : Store) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  reg : ∀ i, s.reg i ≤ B
  mem : ∀ a, s.mem a ≤ B

theorem Small.write {B : Nat} {s : Store} (h : Small B s) {i x : Nat} (hi : 3 ≤ i) (hx : x ≤ B) :
    Small B ⟨write s.reg i x, s.mem⟩ where
  zero := by simp only [write_apply]; rw [ite_eq_right (by omega)]; exact h.zero
  one := by simp only [write_apply]; rw [ite_eq_right (by omega)]; exact h.one
  reg j := by simp only [write_apply]; split; exact hx; exact h.reg j
  mem := h.mem

theorem Ex.small {lo B : Nat} {c s t s'} (he : Ex lo B c s t s') (hs : Small B s) : Small B s' := by
  induction he with
  | skip => exact hs
  | const h1 h2 => exact hs.write h1 h2
  | add h1 h2 => exact hs.write h1 h2
  | sub h1 h2 => exact hs.write h1 (Nat.le_trans (Nat.sub_le _ _) (hs.reg _))
  | load h1 h2 => exact hs.write h1 (hs.mem _)
  | @store s i j h1 =>
    exact ⟨hs.zero, hs.one, hs.reg, fun a => by
      simp only [write_apply]; split; exact hs.reg j; exact hs.mem a⟩
  | seq _ _ h1 h2 => exact h2 (h1 hs)
  | yes _ _ h2 => exact h2 hs
  | no _ _ h2 => exact h2 hs
  | stop _ => exact hs
  | loop _ _ _ h2 h3 => exact h3 (h2 hs)

/-! ## Parts of a run of a machine -/

/-- From `c` the machine gets to `d`, and the steps in between cost at most `t`. -/
def Gets {α : Type} (next : α → Option (α × Nat)) (c : α) (t : Nat) (d : α) : Prop :=
  ∀ t' e, Halts next d t' e → ∃ t'', t'' ≤ t + t' ∧ Halts next c t'' e

theorem Gets.refl {α : Type} {next : α → Option (α × Nat)} {c : α} : Gets next c 0 c :=
  fun t' _ h => ⟨t', by omega, h⟩

theorem Gets.trans {α : Type} {next : α → Option (α × Nat)} {c d e : α} {t t' : Nat}
    (h : Gets next c t d) (h' : Gets next d t' e) : Gets next c (t + t') e := fun u f hf => by
  obtain ⟨v, h1, h2⟩ := h' u f hf
  obtain ⟨w, h3, h4⟩ := h v f h2
  exact ⟨w, by omega, h4⟩

theorem Gets.one {α : Type} {next : α → Option (α × Nat)} {c d : α} {t k : Nat}
    (h : next c = some (d, k)) (hk : k ≤ t) : Gets next c t d :=
  fun u _ hf => ⟨k + u, by omega, .step h hf⟩

theorem Gets.le {α : Type} {next : α → Option (α × Nat)} {c d : α} {t t' : Nat}
    (h : Gets next c t d) (ht : t ≤ t') : Gets next c t' d := fun u f hf => by
  obtain ⟨v, h1, h2⟩ := h u f hf; exact ⟨v, by omega, h2⟩

/-! ## Making a program with jumps -/

/-- The instructions `is` stand in the program `R` from line `l` on. -/
def Stands {I : Type} (R : List I) (l : Nat) (is : List I) : Prop := ∀ i : Nat, i < is.length → R[l + i]? = is[i]?

theorem stands_append {I : Type} {R : List I} {l : Nat} {a b : List I} :
    Stands R l (a ++ b) ↔ Stands R l a ∧ Stands R (l + a.length) b := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h i (by rw [List.length_append]; omega), List.getElem?_append_left hi]
    · rw [Nat.add_assoc, h (a.length + i) (by rw [List.length_append]; omega),
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  · intro ⟨h1, h2⟩ i hi
    by_cases h3 : i < a.length
    · rw [h1 i h3, List.getElem?_append_left h3]
    · rw [List.length_append] at hi
      have := h2 (i - a.length) (by omega)
      rw [show l + a.length + (i - a.length) = l + i by omega] at this
      rw [this, List.getElem?_append_right (by omega)]

/-- A machine that commands can be written for. `lo` and `B` are as in `Ex`. -/
structure Target (lo B : Nat) where
  I : Type
  Cfg : Type
  next : List I → Cfg → Option (Cfg × Nat)
  /-- The machine is at a line with this store. -/
  At : Nat → Store → Cfg → Prop
  /-- What one instruction of `Cmd` costs at most. -/
  price : Nat
  /-- One instruction without a jump. -/
  basic : Cmd → I
  /-- Go to line `l` if `r i < r j`. -/
  test : Nat → Nat → Nat → List I
  testLength : Nat
  test_length : ∀ l i j, (test l i j).length = testLength
  basic_ok : ∀ {R l c s s' g}, (∀ a b, c ≠ .seq a b) → (∀ i j a b, c ≠ .ifLess i j a b) →
    (∀ i j a, c ≠ .while i j a) → c ≠ .skip → c.Fine lo → Small B s → Ex lo B c s 1 s' → R[l]? = some (basic c) →
    At l s g → ∃ g', Gets (next R) g price g' ∧ At (l + 1) s' g'
  low : 1 < lo
  test_ok : ∀ {R l l' i j s g}, Cmd.Fine.Ok lo i → Cmd.Fine.Ok lo j → Small B s → Stands R l (test l' i j) → At l s g →
    ∃ g', Gets (next R) g price g' ∧ At (if s.reg i < s.reg j then l' else l + testLength) s g'

namespace Target
variable {lo B : Nat} (M : Target lo B)

/-- The instructions for a command that starts at line `l`. -/
def flat (l : Nat) : Cmd → List M.I
  | .skip => []
  | .seq a b => let x := flat l a; x ++ flat (l + x.length) b
  | .ifLess i j a b =>
    let k := M.testLength
    -- the test, then `b`, a jump to the end, and `a`
    let x := flat (l + k) b
    let y := flat (l + k + x.length + k) a
    M.test (l + k + x.length + k) i j ++ (x ++ (M.test (l + k + x.length + k + y.length) 0 1 ++ y))
  | .while i j a =>
    let k := M.testLength
    -- the test, a jump to the end, then `a`, and a jump back
    let x := flat (l + k + k) a
    M.test (l + k + k) i j ++ (M.test (l + k + k + x.length + k) 0 1 ++ (x ++ M.test l 0 1))
  | c => [M.basic c]

variable {M}

/-- **The instructions do what the command says.** -/
theorem flat_ok {R : List M.I} {c : Cmd} {s s' : Store} {t : Nat} (h : Ex lo B c s t s') :
    ∀ {l g}, c.Fine lo → Small B s → Stands R l (M.flat l c) → M.At l s g →
      ∃ g', Gets (M.next R) g (2 * M.price * t) g' ∧ M.At (l + (M.flat l c).length) s' g' := by
  have one : ∀ {c : Cmd} {s s' : Store} {l g}, (∀ a b, c ≠ .seq a b) → (∀ i j a b, c ≠ .ifLess i j a b) →
      (∀ i j a, c ≠ .while i j a) → c ≠ .skip → M.flat l c = [M.basic c] → Ex lo B c s 1 s' →
      c.Fine lo → Small B s → Stands R l (M.flat l c) → M.At l s g →
      ∃ g', Gets (M.next R) g (2 * M.price * 1) g' ∧ M.At (l + (M.flat l c).length) s' g' := by
    intro c s s' l g h1 h2 h3 h4 h5 h6 hf h7 h8 h9
    rw [h5] at h8 ⊢
    obtain ⟨g', h10, h11⟩ := M.basic_ok h1 h2 h3 h4 hf h7 h6 (by simpa using h8 0 (by simp)) h9
    exact ⟨g', h10.le (by omega), h11⟩
  -- a jump that is always taken
  have go : ∀ {s : Store} {l l' g}, Small B s → Stands R l (M.test l' 0 1) → M.At l s g →
      ∃ g', Gets (M.next R) g M.price g' ∧ M.At l' s g' := by
    intro s l l' g h1 h2 h3
    have := M.test_ok ⟨by have := M.low; omega, by decide⟩ ⟨M.low, by decide⟩ h1 h2 h3
    rwa [ite_eq_left (by rw [h1.zero, h1.one]; exact Nat.one_pos)] at this
  induction h with
  | skip => intro l g _ _ _ h; exact ⟨g, Gets.refl.le (by omega), h⟩
  | const h1 h2 =>
    intro l g; exact one (by simp) (by simp) (by simp) (by simp) rfl (.const h1 h2)
  | add h1 h2 => intro l g; exact one (by simp) (by simp) (by simp) (by simp) rfl (.add h1 h2)
  | sub h1 h2 => intro l g; exact one (by simp) (by simp) (by simp) (by simp) rfl (.sub h1 h2)
  | load h1 h2 => intro l g; exact one (by simp) (by simp) (by simp) (by simp) rfl (.load h1 h2)
  | store h1 => intro l g; exact one (by simp) (by simp) (by simp) (by simp) rfl (.store h1)
  | @seq a b s s' s'' t t' ha _ iha ihb =>
    intro l g hf hs hR hg
    simp only [flat, stands_append] at hR ⊢
    obtain ⟨g', h1, h2⟩ := iha hf.1 hs hR.1 hg
    obtain ⟨g'', h3, h4⟩ := ihb hf.2 (ha.small hs) hR.2 h2
    exact ⟨g'', (h1.trans h3).le (by rw [Nat.mul_add]; omega), by
      rwa [List.length_append, ← Nat.add_assoc]⟩
  | @yes i j a b s s' t h _ ih =>
    intro l g hf hs hR hg
    simp only [flat, stands_append, M.test_length, List.length_append] at hR ⊢
    obtain ⟨g', h1, h2⟩ := M.test_ok hf.1 hf.2.1 hs hR.1 hg
    rw [ite_eq_left h] at h2
    obtain ⟨g'', h3, h4⟩ := ih hf.2.2.1 hs hR.2.2.2 h2
    refine ⟨g'', (h1.trans h3).le (by rw [Nat.mul_add]; omega), ?_⟩
    simpa only [Nat.add_assoc] using h4
  | @no i j a b s s' t h hb ih =>
    intro l g hf hs hR hg
    simp only [flat, stands_append, M.test_length, List.length_append] at hR ⊢
    obtain ⟨g', h1, h2⟩ := M.test_ok hf.1 hf.2.1 hs hR.1 hg
    rw [ite_eq_right h] at h2
    obtain ⟨g'', h3, h4⟩ := ih hf.2.2.2 hs hR.2.1 h2
    obtain ⟨g₃, h5, h6⟩ := go (hb.small hs) hR.2.2.1 h4
    refine ⟨g₃, ((h1.trans h3).trans h5).le (by rw [Nat.mul_add]; omega), ?_⟩
    simpa only [Nat.add_assoc] using h6
  | @stop i j a s h =>
    intro l g hf hs hR hg
    simp only [flat, stands_append, M.test_length, List.length_append] at hR ⊢
    obtain ⟨g', h1, h2⟩ := M.test_ok hf.1 hf.2.1 hs hR.1 hg
    rw [ite_eq_right h] at h2
    obtain ⟨g₃, h5, h6⟩ := go hs hR.2.1 h2
    refine ⟨g₃, (h1.trans h5).le (by omega), ?_⟩
    simpa only [Nat.add_assoc] using h6
  | @loop i j a s s' s'' t t' h ha _ iha ihb =>
    intro l g hf hs hR hg
    have hR' := hR
    simp only [flat, stands_append, M.test_length] at hR
    obtain ⟨g', h1, h2⟩ := M.test_ok hf.1 hf.2.1 hs hR.1 hg
    rw [ite_eq_left h] at h2
    obtain ⟨g'', h3, h4⟩ := iha hf.2.2 hs hR.2.2.1 h2
    obtain ⟨g₃, h5, h6⟩ := go (ha.small hs) hR.2.2.2 h4
    obtain ⟨g₄, h7, h8⟩ := ihb hf (ha.small hs) hR' h6
    exact ⟨g₄, (((h1.trans h3).trans h5).trans h7).le (by simp only [Nat.mul_add]; omega), h8⟩

end Target

/-! ## The word RAM -/

/-- An instruction of the word RAM. -/
def wordInstr : Cmd → WordRam.Instr
  | .const i c => .const i c
  | .add i j k => .compute .add i j k
  | .sub i j k => .compute .sub i j k
  | .load i j => .load i j
  | .store i j => .store i j
  | _ => .const 0 0

def wordTarget (lo B w : Nat) (hB : B < 2 ^ w) (hlo : 1 < lo) : Target lo B where
  I := WordRam.Instr
  Cfg := WordRam.Config
  next := WordRam.step w
  At l s g := g = ⟨l, s.reg, s.mem⟩
  price := 1
  basic := wordInstr
  test l i j := [.jump l i j]
  testLength := 1
  test_length _ _ _ := rfl
  low := hlo
  basic_ok := by
    intro R l c s s' g h1 h2 h3 h4 _ hs h hR hg
    subst hg
    have hw : ∀ {x}, x ≤ B → x % 2 ^ w = x := fun hx => Nat.mod_eq_of_lt (by omega)
    generalize ht : (1 : Nat) = n at h
    cases h with
    | const _ h6 =>
      exact ⟨_, .one (k := 1) (by simp only [WordRam.step, hR, wordInstr, hw h6] <;> rfl) (by omega), rfl⟩
    | add _ h6 =>
      exact ⟨_, .one (k := 1) (by
        simp only [WordRam.step, hR, wordInstr, WordRam.Calc.value, hw h6] <;> rfl) (by omega), rfl⟩
    | @sub _ i j k _ h6 =>
      have h7 : (s.reg j + 2 ^ w - s.reg k) % 2 ^ w = s.reg j - s.reg k := by
        have := hs.reg j
        rw [show s.reg j + 2 ^ w - s.reg k = (s.reg j - s.reg k) + 2 ^ w by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      exact ⟨_, .one (k := 1) (by
        simp only [WordRam.step, hR, wordInstr, WordRam.Calc.value, h7] <;> rfl) (by omega), rfl⟩
    | load => exact ⟨_, .one (k := 1) (by simp only [WordRam.step, hR, wordInstr] <;> rfl) (by omega), rfl⟩
    | store => exact ⟨_, .one (k := 1) (by simp only [WordRam.step, hR, wordInstr] <;> rfl) (by omega), rfl⟩
    | skip => exact absurd rfl h4
    | seq => exact absurd rfl (h1 _ _)
    | yes => exact absurd rfl (h2 _ _ _ _)
    | no => exact absurd rfl (h2 _ _ _ _)
    | stop => exact absurd rfl (h3 _ _ _)
    | loop => exact absurd rfl (h3 _ _ _)
  test_ok := by
    intro R l l' i j s g _ _ hs hR hg
    subst hg
    have hR : R[l]? = some (.jump l' i j) := by simpa using hR 0 (by simp)
    exact ⟨_, .one (k := 1) (by simp only [WordRam.step, hR] <;> rfl) (by omega), rfl⟩

/-! ## The RAM that pays for each digit -/

/-- An instruction of the RAM that pays for each digit. -/
def logInstr : Cmd → LogRam.Instr
  | .const i c => .const i c
  | .add i j k => .add i j k
  | .sub i j k => .sub i j k
  | .load i j => .load i j
  | .store i j => .store i j
  | _ => .const 0 0

theorem len_mono {a b : Nat} (h : a ≤ b) : len a ≤ len b := by
  simp only [len, Int.natAbs_natCast]; have := log2_mono h; omega

/-- The registers are the first cells of the memory. Cell 2 is used by the tests. -/
def LogAt (lo : Nat) (l : Nat) (s : Store) (g : LogRam.Config) : Prop :=
  g.line = l ∧ (∀ i, i < lo → i ≠ 2 → g.mem i = s.reg i) ∧ ∀ a, lo ≤ a → g.mem a = s.mem a

theorem LogAt.reg {lo l : Nat} {s : Store} {g : LogRam.Config} (h : LogAt lo l s g) {i x : Nat}
    (hi : i < lo) : LogAt lo (l + 1) ⟨write s.reg i x, s.mem⟩ ⟨l + 1, write g.mem i (x : Int)⟩ := by
  refine ⟨rfl, fun j hj hj2 => ?_, fun a ha => ?_⟩ <;> simp only [write_apply]
  · split
    · rfl
    · exact h.2.1 j hj hj2
  · rw [ite_eq_right (by omega)]; exact h.2.2 a ha

def logTarget (lo B : Nat) (hlo : 2 < lo) : Target lo B where
  I := LogRam.Instr
  Cfg := LogRam.Config
  next := LogRam.step
  At := LogAt lo
  price := 3 * len B
  basic := logInstr
  test l i j := [.sub 2 j i, .jump l 2]
  testLength := 2
  test_length _ _ _ := rfl
  low := by omega
  basic_ok := by
    intro R l c s s' g h1 h2 h3 h4 hf hs h hR hg
    have hl := hg.1
    have hB : 1 ≤ len B := LogRam.len_pos _
    have reg : ∀ {i}, Cmd.Fine.Ok lo i → g.mem i = s.reg i := fun h => hg.2.1 _ h.1 h.2
    have hr := fun i => len_mono (hs.reg i)
    have hm := fun i => len_mono (hs.mem i)
    subst hl
    generalize ht : (1 : Nat) = n at h
    cases h with
    | const =>
      exact ⟨_, .one (k := 1) (by simp only [LogRam.step, hR, logInstr] <;> rfl) (by omega), hg.reg hf.1⟩
    | @add _ i j k =>
      refine ⟨_, .one (by simp only [LogRam.step, hR, logInstr, reg hf.2.1, reg hf.2.2] <;> rfl) ?_,
        hg.reg hf.1.1⟩
      have := hr j; have := hr k; omega
    | @sub _ i j k _ h6 =>
      refine ⟨_, .one (by
        simp only [LogRam.step, hR, logInstr, reg hf.2.1, reg hf.2.2, ← Int.ofNat_sub h6] <;> rfl) ?_,
        hg.reg hf.1.1⟩
      have := hr j; have := hr k; omega
    | @load _ i j _ h6 =>
      refine ⟨_, .one (by
        simp only [LogRam.step, hR, logInstr, reg hf.2, Int.toNat_natCast, hg.2.2 _ h6]
        rw [ite_eq_right (by omega)]) ?_, hg.reg hf.1.1⟩
      have := hr j; have := hm (s.reg j); omega
    | @store _ i j h6 =>
      refine ⟨_, .one (by
        simp only [LogRam.step, hR, logInstr, reg hf.1, reg hf.2, Int.toNat_natCast]
        rw [ite_eq_right (by omega)]) ?_, rfl, fun a ha ha2 => ?_, fun a ha => ?_⟩
      · have := hr i; have := hr j; omega
      · simp only [write_apply]; rw [ite_eq_right (by omega)]; exact hg.2.1 a ha ha2
      · simp only [write_apply]; split
        · rfl
        · exact hg.2.2 a ha
    | skip => exact absurd rfl h4
    | seq => exact absurd rfl (h1 _ _)
    | yes => exact absurd rfl (h2 _ _ _ _)
    | no => exact absurd rfl (h2 _ _ _ _)
    | stop => exact absurd rfl (h3 _ _ _)
    | loop => exact absurd rfl (h3 _ _ _)
  test_ok := by
    intro R l l' i j s g hi hj hs hR hg
    have hl := hg.1
    subst hl
    have hR0 : R[g.line]? = some (.sub 2 j i) := by simpa using hR 0 (by simp)
    have hR1 : R[g.line + 1]? = some (.jump l' 2) := by simpa using hR 1 (by simp)
    have e1 : g.mem i = s.reg i := hg.2.1 _ hi.1 hi.2
    have e2 : g.mem j = s.reg j := hg.2.1 _ hj.1 hj.2
    have h1 := len_mono (hs.reg i)
    have h2 := len_mono (hs.reg j)
    have h3 : len ((s.reg j : Int) - s.reg i) ≤ len B := by
      have h4 : ((s.reg j : Int) - s.reg i).natAbs ≤ B := by
        have := hs.reg i; have := hs.reg j; omega
      have := log2_mono h4
      simp only [len, Int.natAbs_natCast]; omega
    let d := (s.reg j : Int) - s.reg i
    refine ⟨⟨if s.reg i < s.reg j then l' else g.line + 2, write g.mem 2 d⟩, ?_, rfl,
      fun k hk hk2 => ?_, fun a ha => ?_⟩
    · refine Gets.le (.trans (.one (d := ⟨g.line + 1, write g.mem 2 d⟩)
        (k := len (s.reg j) + len (s.reg i)) (by simp only [LogRam.step, hR0, e1, e2] <;> rfl)
        (Nat.le_refl _)) (.one (k := len d) ?_ (Nat.le_refl _)))
        (by change _ + len ((s.reg j : Int) - s.reg i) ≤ _; omega)
      simp only [LogRam.step, hR1, write_apply, ite_true, d]
      by_cases h5 : s.reg i < s.reg j
      · rw [ite_eq_left h5, ite_eq_left (by omega)]
      · rw [ite_eq_right h5, ite_eq_right (by omega)]
    · simp only [write_apply]; rw [ite_eq_right hk2]; exact hg.2.1 k hk hk2
    · simp only [write_apply]; rw [ite_eq_right (by omega)]; exact hg.2.2 a ha

end BetterBound.Machines
