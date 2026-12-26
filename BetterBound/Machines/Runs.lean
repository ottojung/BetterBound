import BetterBound.Machines.Cmd
/-!
# Rules for the small language

`Run lo B c s t Q`: from the store `s` the command `c` ends after at most `t` instructions, in a store
as `Q` says.
-/
namespace BetterBound.Machines

def Run (lo B : Nat) (c : Cmd) (s : Store) (t : Nat) (Q : Store → Prop) : Prop :=
  ∃ t' s', Ex lo B c s t' s' ∧ t' ≤ t ∧ Q s'

section
variable {lo B : Nat} {s : Store} {Q Q' : Store → Prop} {t t' : Nat}

theorem Run.mono {c} (h : Run lo B c s t Q) (ht : t ≤ t') (hq : ∀ s', Q s' → Q' s') : Run lo B c s t' Q' := by
  obtain ⟨u, s', h1, h2, h3⟩ := h; exact ⟨u, s', h1, by omega, hq _ h3⟩

theorem Run.seq {a b} (h : Run lo B a s t fun s' => Run lo B b s' t' Q) :
    Run lo B (.seq a b) s (t + t') Q := by
  obtain ⟨u, s', h1, h2, u', s'', h3, h4, h5⟩ := h
  exact ⟨_, _, .seq h1 h3, by omega, h5⟩

theorem Run.skip (h : Q s) : Run lo B .skip s 0 Q := ⟨0, _, .skip, by omega, h⟩

theorem Run.const {i c} (h1 : 3 ≤ i) (h2 : c ≤ B) (h : Q ⟨write s.reg i c, s.mem⟩) :
    Run lo B (.const i c) s 1 Q := ⟨1, _, .const h1 h2, by omega, h⟩

theorem Run.add {i j k} (h1 : 3 ≤ i) (h2 : s.reg j + s.reg k ≤ B)
    (h : Q ⟨write s.reg i (s.reg j + s.reg k), s.mem⟩) : Run lo B (.add i j k) s 1 Q :=
  ⟨1, _, .add h1 h2, by omega, h⟩

theorem Run.sub {i j k} (h1 : 3 ≤ i) (h2 : s.reg k ≤ s.reg j)
    (h : Q ⟨write s.reg i (s.reg j - s.reg k), s.mem⟩) : Run lo B (.sub i j k) s 1 Q :=
  ⟨1, _, .sub h1 h2, by omega, h⟩

theorem Run.load {i j} (h1 : 3 ≤ i) (h2 : lo ≤ s.reg j)
    (h : Q ⟨write s.reg i (s.mem (s.reg j)), s.mem⟩) : Run lo B (.load i j) s 1 Q :=
  ⟨1, _, .load h1 h2, by omega, h⟩

theorem Run.store {i j} (h1 : lo ≤ s.reg i)
    (h : Q ⟨s.reg, write s.mem (s.reg i) (s.reg j)⟩) : Run lo B (.store i j) s 1 Q :=
  ⟨1, _, .store h1, by omega, h⟩

theorem Run.ifLess {i j a b} (h1 : s.reg i < s.reg j → Run lo B a s t Q)
    (h2 : ¬ s.reg i < s.reg j → Run lo B b s t Q) : Run lo B (.ifLess i j a b) s (t + 1) Q := by
  by_cases h : s.reg i < s.reg j
  · obtain ⟨u, s', h3, h4, h5⟩ := h1 h; exact ⟨_, _, .yes h h3, by omega, h5⟩
  · obtain ⟨u, s', h3, h4, h5⟩ := h2 h; exact ⟨_, _, .no h h3, by omega, h5⟩

/-- A loop that goes round `n` times. `I n` holds when `n` rounds are left. -/
theorem Run.while {i j a c} (I : Nat → Store → Prop) (stop : ∀ s, I 0 s → ¬ s.reg i < s.reg j ∧ Q s)
    (round : ∀ n s, I (n + 1) s → s.reg i < s.reg j ∧ Run lo B a s c (I n)) :
    ∀ n s, I n s → Run lo B (.while i j a) s (n * (c + 1) + 1) Q := by
  intro n
  induction n with
  | zero => intro s h; obtain ⟨h1, h2⟩ := stop s h; exact ⟨_, _, .stop h1, by omega, h2⟩
  | succ n ih =>
    intro s h
    obtain ⟨h1, u, s', h2, h3, h4⟩ := round n s h
    obtain ⟨u', s'', h5, h6, h7⟩ := ih s' h4
    refine ⟨_, _, .loop h1 h2 h5, ?_, h7⟩
    rw [Nat.add_mul]; omega

theorem write_same {α : Type} (f : Nat → α) (i : Nat) (x : α) : write f i x i = x := by
  simp [write_apply]

theorem write_other {α : Type} (f : Nat → α) {i j : Nat} (x : α) (h : j ≠ i) : write f i x j = f j := by
  simp only [write_apply]; rw [ite_eq_right h]

/-- Commands one after another. -/
def Cmd.all : List Cmd → Cmd
  | [] => .skip
  | [c] => c
  | c :: cs => .seq c (Cmd.all cs)

/-- Work out what registers and cells hold after some writes. -/
macro "look" : tactic =>
  `(tactic| simp (discharger := omega) only [write_same, write_other] at *)
end

end BetterBound.Machines
