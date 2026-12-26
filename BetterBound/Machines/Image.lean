import BetterBound.Machines.LowerAll
import BetterBound.Data
/-!
# Inputs and answers in the memory of a RAM

`image` is the input of a program as a list of words, and `Reads` says which value a word stands for.
-/
namespace BetterBound.Machines

mutual
/-- With the memory `m`, the word `n` stands for the value `d`: `#f` is 0, `#t` is 1, a number is moved
up by `K`, and a vector is the address of its length, behind which its cells lie. The word alone does not
say which kind of value it is: the same word can be a number and an address. -/
def Reads (K : Nat) (m : Nat → Nat) (n : Nat) : Data → Prop
  | .int z => (n : Int) = z + K
  | .bool b => n = b.toNat
  | .vec ds => m n = ds.length ∧ ReadsAll K m (n + 1) ds
/-- The cells from the address `a` on stand for the values `ds`. -/
def ReadsAll (K : Nat) (m : Nat → Nat) (a : Nat) : List Data → Prop
  | [] => True
  | d :: ds => Reads K m (m a) d ∧ ReadsAll K m (a + 1) ds
end

/-- The addresses of vectors that lie one after another from `a` on. -/
def addresses (a : Nat) : Heap → List Nat
  | [] => []
  | cells :: H => a :: addresses (a + cells.length + 1) H

/-- The word for a value. -/
def word (K : Nat) (A : List Nat) : Val → Nat
  | .int z => (z + K).toNat
  | .bool b => b.toNat
  | .vec id => A.getD id 0

/-- The length and then the cells of each vector. -/
def blocks (K : Nat) (A : List Nat) : Heap → List Nat
  | [] => []
  | cells :: H => cells.length :: cells.map (word K A) ++ blocks K A H

/-- The words that the machine starts with. The vectors lie from the address `lo` on. The first cells are
0, 1, 0, the first free address, `K`, and then the values `vs`. -/
def image (lo K : Nat) (vs : List Val) (H : Heap) : List Nat :=
  let A := addresses lo H
  let b := blocks K A H
  let first := [0, 1, 0, lo + b.length, K] ++ vs.map (word K A)
  first ++ List.replicate (lo - first.length) 0 ++ b

/-- The input `args` as words. -/
def input (lo K : Nat) (args : List Data) : List Nat :=
  let r := putAll args []
  image lo K r.1 r.2

/-! ## What the memory shows -/

/-- Only the memory from `lo` on counts. -/
theorem Rep.congr {lo K : Nat} {A : List Nat} {H : Heap} {mem mem' : Nat → Nat} {top : Nat}
    (h : Rep lo K A H mem top) (he : ∀ a, lo ≤ a → mem' a = mem a) : Rep lo K A H mem' top := by
  refine ⟨h.size, h.low, fun h1 h2 => ?_, h.apart⟩
  obtain ⟨b1, b2, b3, b4⟩ := h.block h1 h2
  exact ⟨b1, b2, by rw [he _ b1, b3], fun i v hv => by rw [he _ (by omega)]; exact b4 i v hv⟩

section
variable {lo K : Nat} {A : List Nat} {H : Heap} {mem : Nat → Nat} {top : Nat} (h : Rep lo K A H mem top)
include h
set_option linter.unusedSectionVars false

mutual
theorem reads_of_shows : ∀ (d : Data) {v : Val} {n : Nat}, Shows H v d → Enc K A v n → Reads K mem n d
  | .int z, v, n, hs, he => by simp only [Shows] at hs; subst hs; exact he.1
  | .bool b, v, n, hs, he => by simp only [Shows] at hs; subst hs; exact he
  | .vec ds, v, n, hs, he => by
    simp only [Shows] at hs
    obtain ⟨id, cells, rfl, h1, h2⟩ := hs
    obtain ⟨b1, b2, b3, b4⟩ := h.block he h1
    exact ⟨by rw [b3, h2.length], readsAll_of_shows ds h2 b4⟩
theorem readsAll_of_shows : ∀ (ds : List Data) {vs : List Val} {a : Nat}, ShowsAll H vs ds →
    (∀ i v, vs[i]? = some v → Enc K A v (mem (a + i))) → ReadsAll K mem a ds
  | [], _, _, _, _ => trivial
  | d :: ds, vs, a, hs, he => by
    simp only [ShowsAll] at hs
    obtain ⟨v, vs', rfl, h1, h2⟩ := hs
    exact ⟨reads_of_shows d h1 (he 0 v rfl), readsAll_of_shows ds h2 fun i v hv => by
      have := he (i + 1) v (by simpa using hv)
      rwa [show a + 1 + i = a + (i + 1) by omega]⟩
end
end

/-! ## The input is laid out as it should be -/

/-- Every vector that a value names is there. -/
def Known (n : Nat) (v : Val) : Prop := ∀ id, v = .vec id → id < n

mutual
theorem put_known : ∀ (d : Data) (h : Heap), (∀ cells ∈ h, ∀ v ∈ cells, Known h.length v) →
    Known (d.put h).2.length (d.put h).1 ∧ ∀ cells ∈ (d.put h).2, ∀ v ∈ cells, Known (d.put h).2.length v
  | .int _, h, hh | .bool _, h, hh => ⟨by simp [Data.put, Known], hh⟩
  | .vec ds, h, hh => by
    obtain ⟨h1, h2⟩ := putAll_known ds h hh
    simp only [Data.put, List.length_append, List.length_cons, List.length_nil]
    refine ⟨fun id e => by cases e; omega, fun cells hc v hv id e => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · have := h2 cells hc v hv id e; omega
    · cases List.mem_singleton.mp hc
      have := h1 v hv id e; omega
theorem putAll_known : ∀ (ds : List Data) (h : Heap), (∀ cells ∈ h, ∀ v ∈ cells, Known h.length v) →
    (∀ v ∈ (putAll ds h).1, Known (putAll ds h).2.length v) ∧
      ∀ cells ∈ (putAll ds h).2, ∀ v ∈ cells, Known (putAll ds h).2.length v
  | [], h, hh => ⟨by simp [putAll], hh⟩
  | d :: ds, h, hh => by
    obtain ⟨h1, h2⟩ := put_known d h hh
    obtain ⟨h3, h4⟩ := putAll_known ds _ h2
    simp only [putAll]
    refine ⟨fun v hv id e => ?_, h4⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · obtain ⟨h', e'⟩ := (putAll_spec ds (d.put h).2).1
      have := h1 id e
      rw [e', List.length_append]; omega
    · exact h3 v hv id e
end

theorem length_addresses (a : Nat) (H : Heap) : (addresses a H).length = H.length := by
  induction H generalizing a with
  | nil => rfl
  | cons c H ih => simp [addresses, ih]

theorem enc_word {K : Nat} {A : List Nat} {v : Val} (hf : Fits K v) (hk : Known A.length v) :
    Enc K A v (word K A v) := by
  cases v with
  | int z => simp only [Fits] at hf; simp only [Enc, word]; omega
  | bool b => rfl
  | vec id =>
    have := hk id rfl
    simp only [Enc, word, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl

/-- The vectors in the memory from `a` on. -/
theorem blocks_ok {K : Nat} {A : List Nat} {mem : Nat → Nat} : ∀ (H : Heap) (a : Nat),
    (∀ i x, (blocks K A H)[i]? = some x → mem (a + i) = x) →
    (∀ {id b : Nat} {cells : List Val}, (addresses a H)[id]? = some b → H[id]? = some cells →
      a ≤ b ∧ b + cells.length + 1 ≤ a + (blocks K A H).length ∧ mem b = cells.length ∧
      ∀ i v, cells[i]? = some v → mem (b + 1 + i) = word K A v) ∧
    ∀ {id id' b b' : Nat} {cells : List Val}, id < id' → (addresses a H)[id]? = some b →
      (addresses a H)[id']? = some b' → H[id]? = some cells → b + cells.length + 1 ≤ b'
  | [], a, _ => ⟨by simp, by simp⟩
  | c :: H, a, hm => by
    have hlen : (blocks K A (c :: H)).length = c.length + 1 + (blocks K A H).length := by simp [blocks]; omega
    obtain ⟨h1, h2⟩ := blocks_ok (K := K) (A := A) (mem := mem) H (a + c.length + 1) fun i x hx => by
      have := hm (c.length + 1 + i) x (by
        simp only [blocks]
        rw [List.getElem?_append_right (by simp <;> omega)]
        simpa using hx)
      rwa [show a + c.length + 1 + i = a + (c.length + 1 + i) by omega]
    constructor
    · intro id b cells hb hc
      obtain _ | id := id
      · cases hb; cases hc
        refine ⟨Nat.le_refl _, by omega, hm 0 _ rfl, fun i v hv => ?_⟩
        have hi := (List.getElem?_eq_some_iff.mp hv).1
        have := hm (i + 1) (word K A v) (by
          simp only [blocks, List.cons_append, List.getElem?_cons_succ]
          rw [List.getElem?_append_left (by simpa using hi)]; simp [hv])
        rwa [show a + 1 + i = a + (i + 1) by omega]
      · obtain ⟨b1, b2, b3, b4⟩ := h1 (id := id) (by simpa [addresses] using hb) (by simpa using hc)
        exact ⟨by omega, by omega, b3, b4⟩
    · intro id id' b b' cells hi hb hb' hc
      obtain _ | id' := id'
      · omega
      obtain _ | id := id
      · cases hb; cases hc
        have hb' : (addresses (a + c.length + 1) H)[id']? = some b' := by simpa [addresses] using hb'
        have h3 : id' < H.length := by
          have := (List.getElem?_eq_some_iff.mp hb').1; rwa [length_addresses] at this
        exact (h1 hb' (List.getElem?_eq_getElem h3)).1
      · exact h2 (id := id) (id' := id') (by omega) (by simpa [addresses] using hb)
          (by simpa [addresses] using hb') (by simpa using hc)

section
variable {lo K : Nat} {vs : List Val} {H : Heap}

theorem image_length (hlo : 5 + vs.length ≤ lo) :
    (image lo K vs H).length = lo + (blocks K (addresses lo H) H).length := by
  simp [image]; omega

theorem image_first (hlo : 5 + vs.length ≤ lo) :
    (image lo K vs H).getD 0 0 = 0 ∧ (image lo K vs H).getD 1 0 = 1 ∧
    (image lo K vs H).getD 3 0 = (image lo K vs H).length ∧ (image lo K vs H).getD 4 0 = K ∧
    ∀ i v, vs[i]? = some v → (image lo K vs H).getD (5 + i) 0 = word K (addresses lo H) v := by
  refine ⟨rfl, rfl, (image_length hlo).symm ▸ rfl, rfl, fun i v hv => ?_⟩
  have hi := (List.getElem?_eq_some_iff.mp hv).1
  simp only [image, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp)]
  simp [hv]

theorem image_rep (hlo : 5 + vs.length ≤ lo) (hk : ∀ cells ∈ H, ∀ v ∈ cells, Known H.length v)
    (hf : ∀ cells ∈ H, ∀ v ∈ cells, Fits K v) :
    Rep lo K (addresses lo H) H (fun i => (image lo K vs H).getD i 0) (image lo K vs H).length := by
  obtain ⟨h1, h2⟩ := blocks_ok (K := K) (A := addresses lo H) (mem := fun i => (image lo K vs H).getD i 0) H lo
    fun i x hx => by
      simp only [image, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, List.length_map]
      rw [show lo + i - (0 + 1 + 1 + 1 + 1 + 1 + vs.length + (lo - (0 + 1 + 1 + 1 + 1 + 1 + vs.length))) = i by
        omega, hx]
      rfl
  have hl := image_length (K := K) (H := H) hlo
  refine ⟨length_addresses _ _, by omega, fun ha hc => ?_, fun hi ha ha' hc _ => h2 hi ha ha' hc⟩
  obtain ⟨b1, b2, b3, b4⟩ := h1 ha hc
  refine ⟨b1, by omega, b3, fun i v hv => ?_⟩
  rw [b4 i v hv]
  exact enc_word (hf _ (List.mem_of_getElem? hc) v (List.mem_of_getElem? hv)) (by
    rw [length_addresses]; exact hk _ (List.mem_of_getElem? hc) v (List.mem_of_getElem? hv))
end
end BetterBound.Machines
