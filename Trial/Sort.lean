import Trial.Rules
import Trial.Syntax
namespace Steps.Sort

def reference : Program := scheme! "
(define (swap xs i j)
  (let* ((x (vector-ref xs i)))
    (vector-set! xs i (vector-ref xs j))
    (vector-set! xs j x)))

; go along the list and swap neighbours that are out of order
(define (pass xs i)
  (if (< (+ i 1) (vector-length xs))
      (begin
        (if (< (vector-ref xs (+ i 1)) (vector-ref xs i))
            (swap xs i (+ i 1)))
        (pass xs (+ i 1)))))

(define (passes xs left)
  (if (= left 0)
      xs
      (begin
        (pass xs 0)
        (passes xs (- left 1)))))

(define (sort-bytes xs)
  (passes xs (vector-length xs)))"

/-! ## Bubble sort on lists -/

def Sorted (l : List Nat) : Prop := l.Pairwise (· ≤ ·)

/-- A pass over `c :: l`. -/
def carry (c : Nat) : List Nat → List Nat
  | [] => [c]
  | y :: r => if y < c then y :: carry c r else c :: carry y r

/-- A pass over a list. -/
def pass : List Nat → List Nat
  | [] => []
  | c :: r => carry c r

theorem carry_perm (c : Nat) : ∀ l, (carry c l).Perm (c :: l)
  | [] => List.Perm.refl _
  | y :: r => by
    unfold carry
    split
    · exact ((carry_perm c r).cons y).trans (List.Perm.swap c y r)
    · exact (carry_perm y r).cons c

theorem pass_perm : ∀ l, (pass l).Perm l
  | [] => List.Perm.refl _
  | c :: r => carry_perm c r

/-- A pass ends with the largest byte it saw. -/
theorem carry_last (c : Nat) : ∀ l, ∃ X m, carry c l = X ++ [m] ∧
    (∀ x ∈ X, x ≤ m) ∧ c ≤ m ∧ ∀ y ∈ l, y ≤ m
  | [] => ⟨[], c, rfl, by simp, Nat.le_refl _, by simp⟩
  | y :: r => by
    unfold carry
    split
    · obtain ⟨X, m, h, hX, hc, hr⟩ := carry_last c r
      refine ⟨y :: X, m, by rw [h]; rfl, ?_, hc, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hX x hx
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact hr z hz
    · obtain ⟨X, m, h, hX, hc, hr⟩ := carry_last y r
      refine ⟨c :: X, m, by rw [h]; rfl, ?_, by omega, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hX x hx
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hc
        · exact hr z hz

/-- A pass changes nothing in a sorted list that starts no lower than `c`. -/
theorem carry_sorted (c : Nat) : ∀ B, Sorted B → (∀ b ∈ B, c ≤ b) →
    carry c B = c :: B
  | [], _, _ => rfl
  | b :: B, hB, hc => by
    unfold Sorted at hB
    rw [List.pairwise_cons] at hB
    have hcb := hc b (by simp)
    rw [carry, ite_eq_right (by omega), carry_sorted b B hB.2 hB.1]

/-- A pass over `l ++ B`, where `B` is sorted and nothing before it is larger. -/
theorem carry_append (B : List Nat) (hB : Sorted B) : ∀ (l : List Nat) c,
    (∀ a ∈ c :: l, ∀ b ∈ B, a ≤ b) → carry c (l ++ B) = carry c l ++ B
  | [], c, h => by
    rw [List.nil_append, carry_sorted c B hB (h c (by simp))]; rfl
  | y :: l, c, h => by
    simp only [List.cons_append, carry]
    have hc : ∀ a ∈ c :: l, ∀ b ∈ B, a ≤ b := fun a ha =>
      h a (by rcases List.mem_cons.mp ha with rfl | ha <;> simp [*])
    have hy : ∀ a ∈ y :: l, ∀ b ∈ B, a ≤ b := fun a ha =>
      h a (by rcases List.mem_cons.mp ha with rfl | ha <;> simp [*])
    split
    · rw [carry_append B hB l c hc]; rfl
    · rw [carry_append B hB l y hy]; rfl

/-- `k` passes. -/
def passes : Nat → List Nat → List Nat
  | 0, l => l
  | k + 1, l => passes k (pass l)

/-- After `k` passes the last `k` bytes are the largest, in order. -/
theorem passes_split : ∀ (k : Nat) (A B : List Nat), k ≤ A.length → Sorted B →
    (∀ a ∈ A, ∀ b ∈ B, a ≤ b) →
    ∃ A' B', passes k (A ++ B) = A' ++ B' ∧ A'.length + k = A.length ∧ Sorted B' ∧
      (A' ++ B').Perm (A ++ B)
  | 0, A, B, _, hB, _ => ⟨A, B, rfl, by simp, hB, List.Perm.refl _⟩
  | k + 1, A, B, hk, hB, hAB => by
    obtain ⟨a, A₁, rfl⟩ : ∃ a A₁, A = a :: A₁ := by
      cases A with
      | nil => simp at hk
      | cons a A₁ => exact ⟨a, A₁, rfl⟩
    obtain ⟨X, m, hX, hXm, ham, hA₁m⟩ := carry_last a A₁
    have hp : pass (a :: A₁ ++ B) = X ++ (m :: B) := by
      simp only [List.cons_append, pass]
      rw [carry_append B hB A₁ a hAB, hX]; simp
    have hpX : (X ++ [m]).Perm (a :: A₁) := hX ▸ carry_perm a A₁
    have hmem : ∀ x ∈ X ++ [m], x ∈ a :: A₁ := fun x hx => hpX.subset hx
    have hlen : X.length + 1 = A₁.length + 1 := by simpa using hpX.length_eq
    have hmB : ∀ b ∈ B, m ≤ b := fun b hb => hAB m (hmem m (by simp)) b hb
    have hB' : Sorted (m :: B) := by
      unfold Sorted at hB ⊢; exact List.pairwise_cons.mpr ⟨hmB, hB⟩
    have hXB : ∀ x ∈ X, ∀ b ∈ m :: B, x ≤ b := by
      intro x hx b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hXm x hx
      · exact hAB x (hmem x (by simp [hx])) b hb
    obtain ⟨A', B', h, hl, hs, hperm⟩ := passes_split k X (m :: B) (by simp at hk; omega) hB' hXB
    refine ⟨A', B', by rw [passes, hp, h], by simp; omega, hs, hperm.trans ?_⟩
    have : (X ++ m :: B).Perm (X ++ [m] ++ B) := by simp
    exact this.trans (hpX.append_right B)

/-- `n` passes sort a list of `n` bytes. -/
theorem passes_sorted (U : List Nat) :
    Sorted (passes U.length U) ∧ (passes U.length U).Perm U := by
  obtain ⟨A', B', h, hl, hs, hp⟩ := passes_split U.length U [] (Nat.le_refl _) (by simp [Sorted])
    (by simp)
  have hA : A' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hA
  rw [List.append_nil] at h
  simp only [List.nil_append, List.append_nil] at hs hp
  rw [h]; exact ⟨hs, hp⟩


theorem length_pass (l : List Nat) : (pass l).length = l.length := (pass_perm l).length_eq

/-! ## The program does that -/

/-- The cells of a vector that holds the numbers `l`. -/
def nums (l : List Nat) : List Val := l.map fun n : Nat => .int n

@[simp, wp] theorem length_nums (l) : (nums l).length = l.length := List.length_map _

theorem swap_spec (D : List Nat) (c y : Nat) (R : List Nat) (t : Nat) :
    Calls reference 0 [.vec 0, .int D.length, .int (D.length + 1 : Nat)]
      ⟨[nums (D ++ c :: y :: R)], t⟩ fun _ s =>
      s = ⟨[nums (D ++ y :: c :: R)], t + 15⟩ := by
  have h0 : (nums (D ++ c :: y :: R))[D.length]? = some (.int c) := by simp [nums]
  have h1 : (nums (D ++ c :: y :: R))[D.length + 1]? = some (.int y) := by simp [nums]
  enter [h0, h1]
  simp [nums]

theorem pass_spec (R : List Nat) : ∀ (D : List Nat) (c t : Nat),
    Calls reference 1 [.vec 0, .int D.length] ⟨[nums (D ++ c :: R)], t⟩ fun _ s =>
      s.heap = [nums (D ++ carry c R)] ∧ s.steps ≤ t + 44 * R.length + 7 := by
  induction R with
  | nil => intro D c t; enter; simp [carry]
  | cons y R ih =>
    intro D c t
    have h0 : (nums (D ++ c :: y :: R))[D.length]? = some (.int c) := by simp [nums]
    have h1 : (nums (D ++ c :: y :: R))[D.length + 1]? = some (.int y) := by simp [nums]
    enter [h0, h1]
    have next (D' c') (hD : D'.length = D.length + 1) (t') (ht : t' ≤ t + 44)
        (h : D ++ carry c (y :: R) = D' ++ carry c' R) :
        Calls reference 1 [.vec 0, .int (D.length + 1 : Nat)] ⟨[nums (D' ++ c' :: R)], t'⟩ fun _ s =>
          s.heap = [nums (D ++ carry c (y :: R))] ∧ s.steps ≤ t + (44 * (R.length + 1) + 7) := by
      rw [← hD, h]
      exact (ih D' c' t').mono fun v s h => ⟨h.1, by omega⟩
    rw [ite_eq_left (by simp)]
    split
    · next hy =>
      refine (swap_spec D c y R _).mono fun v s hs => ?_
      subst hs; step
      simpa using next (D ++ [y]) c (by simp) (t + 44) (by omega) (by simp [carry, hy])
    · next hy =>
      simpa using next (D ++ [c]) y (by simp) (t + 23) (by omega) (by simp [carry, hy])

theorem pass_all (l : List Nat) (t : Nat) :
    Calls reference 1 [.vec 0, .int 0] ⟨[nums l], t⟩ fun _ s =>
      s.heap = [nums (pass l)] ∧ s.steps ≤ t + 44 * l.length + 7 := by
  cases l with
  | nil => enter; simp [pass]
  | cons c R => exact (pass_spec R [] c t).mono fun v s h => ⟨h.1, by have := h.2; simp; omega⟩

theorem passes_spec (k : Nat) : ∀ (l : List Nat) (t : Nat),
    Calls reference 2 [.vec 0, .int k] ⟨[nums l], t⟩ fun v s => v = .vec 0 ∧
      s.heap = [nums (passes k l)] ∧ s.steps ≤ t + k * (44 * l.length + 20) + 5 := by
  induction k with
  | zero => intro l t; enter; simp [passes]
  | succ k ih =>
    intro l t
    enter
    refine (pass_all l _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, hs⟩
    step
    refine (ih (pass l) _).mono fun v s ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩
    rw [length_pass] at h3; rw [Nat.succ_mul]; simp only at hs; omega

theorem spec (l : List Nat) : Calls reference 3 [.vec 0] ⟨[nums l], 0⟩ fun v s =>
    v = .vec 0 ∧ s.heap = [nums (passes l.length l)] ∧
      s.steps ≤ 44 * (l.length * l.length) + 20 * l.length + 9 := by
  enter
  refine (passes_spec l.length l _).mono fun v s ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩
  rw [Nat.mul_add, Nat.mul_left_comm] at h3; omega
#print axioms spec
end Steps.Sort
