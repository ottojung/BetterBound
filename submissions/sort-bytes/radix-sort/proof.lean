import BetterBound.Problems.SortBytes

/-!
# Radix sort

The numbers are dealt on two piles by their lowest binary digit, then by the next one, and so
on for all eight. Every number is on a card, and the piles are chains of cards, so a card moves
by changing one cell. A pass takes 16 steps for each card, and all eight together 128. Writing
the cards and reading them again takes 62 more, and twice the logarithm of the length.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.SortBytes

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- The cells of a vector that holds the numbers `l`. -/
def nums (l : List Nat) : List Val := l.map fun n : Nat => .int n

@[simp, wp] theorem length_nums (l) : (nums l).length = l.length := List.length_map _

/-- Numbers from 0 to 255. -/
def Small (l : List Nat) : Prop := ∀ a ∈ l, a < 256

/-! ## Radix sort on lists

Here a card is a pair: the position of its vector and its number. -/

abbrev Cards := List (Nat × Nat)

/-- The binary digit of `a` at place `k`. -/
def digit (k a : Nat) : Bool := a / 2 ^ k % 2 = 1

/-- The cards with the digit `b` at place `k`. -/
def having (k : Nat) (b : Bool) (l : Cards) : Cards := l.filter fun c => digit k c.2 == b

/-- First the cards with the digit 0 at place `k`, then those with 1, as they were in `l`. -/
def part (k : Nat) (l : Cards) : Cards := having k false l ++ having k true l

theorem part_perm (k : Nat) (l : Cards) : (part k l).Perm l := by
  have h := List.filter_append_perm (fun c : Nat × Nat => digit k c.2 == false) l
  simpa [part, having] using h

/-- The cards are in order of the lowest `k` digits. -/
def LowSorted (k : Nat) (l : Cards) : Prop := l.Pairwise fun a b => a.2 % 2 ^ k ≤ b.2 % 2 ^ k

theorem low_succ (k a : Nat) :
    a % 2 ^ (k + 1) = a % 2 ^ k + if digit k a then 2 ^ k else 0 := by
  rw [Nat.mod_pow_succ, digit]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with h | h <;> simp [h]

theorem LowSorted.part {k : Nat} {l : Cards} (h : LowSorted k l) : LowSorted (k + 1) (part k l) := by
  have same (b : Bool) : LowSorted (k + 1) (having k b l) := by
    refine (List.Pairwise.filter _ h).imp_of_mem fun hx hy hxy => ?_
    have hx := (List.mem_filter.mp hx).2
    have hy := (List.mem_filter.mp hy).2
    simp only [beq_iff_eq] at hx hy
    rw [low_succ, low_succ, hx, hy]; omega
  refine List.pairwise_append.mpr ⟨same false, same true, fun x hx y hy => ?_⟩
  have hx := (List.mem_filter.mp hx).2
  have hy := (List.mem_filter.mp hy).2
  simp only [beq_iff_eq] at hx hy
  have := Nat.mod_lt x.2 (Nat.two_pow_pos k)
  rw [low_succ, low_succ, hx, hy]; simp only [ite_true, Bool.false_eq_true, ite_false]; omega

/-- Dealing turns the order around, and dealing again turns it back. -/
theorem having_reverse (k : Nat) (b : Bool) (l : Cards) :
    having k b l.reverse = (having k b l).reverse := List.filter_reverse

theorem having_append (k : Nat) (b : Bool) (l l' : Cards) :
    having k b (l ++ l') = having k b l ++ having k b l' := List.filter_append ..

/-! ## Cards and piles in the heap -/

/-- The card with the number `a` and, at place 8, the card `next`. -/
def card (a : Nat) (next : Val) : List Val := ((toBits (a + 256)).map Val.bool).set 8 next

theorem digits_length : ∀ a < 256, (toBits (a + 256)).length = 9 := by decide +kernel
theorem digits_get : ∀ a < 256, ∀ k < 8, (toBits (a + 256))[k]? = some (digit k a) := by
  decide +kernel
theorem digits_value : ∀ a < 256, ofBits ((toBits (a + 256)).set 8 false) = a := by decide +kernel

theorem card_length {a : Nat} (ha : a < 256) (v) : (card a v).length = 9 := by
  simp [card, digits_length a ha]
theorem card_next {a : Nat} (ha : a < 256) (v) : (card a v)[8]? = some v := by
  simp [card, digits_length a ha]
theorem card_get {a k : Nat} (ha : a < 256) (hk : k < 8) (v) :
    (card a v)[k]? = some (.bool (digit k a)) := by
  rw [card, List.getElem?_set_ne (by omega), List.getElem?_map, digits_get a ha k hk]; rfl
theorem card_set (a : Nat) (v w) : (card a v).set 8 w = card a w := List.set_set ..

theorem bools_map (l : List Bool) : bools (l.map .bool) = some l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [bools, ih]
theorem card_bools (a : Nat) :
    bools (card a (.bool false)) = some ((toBits (a + 256)).set 8 false) := by
  rw [card, ← List.map_set, bools_map]

/-- In the heap `h`, the value `v` is the pile `l`. -/
def Pile (h : Heap) : Val → Cards → Prop
  | v, [] => v = .bool false
  | v, (i, a) :: l => v = .vec i ∧ a < 256 ∧ ∃ next, h[i]? = some (card a next) ∧ Pile h next l

/-- The vectors of `h` are still there, except perhaps those of the cards `l`. -/
def Keeps (l : Cards) (h h' : Heap) : Prop :=
  ∀ i c, i ∉ l.map Prod.fst → h[i]? = some c → h'[i]? = some c

theorem Pile.keep {l l' : Cards} {h h' : Heap} (hk : Keeps l h h') : ∀ {v}, Pile h v l' →
    (∀ c ∈ l', c.1 ∉ l.map Prod.fst) → Pile h' v l' := by
  induction l' with
  | nil => exact fun hv _ => hv
  | cons c l' ih =>
    rintro v ⟨h1, h2, next, h3, h4⟩ hd
    exact ⟨h1, h2, next, hk _ _ (hd c (by simp)) h3, ih h4 fun c hc => hd c (by simp [hc])⟩

theorem Pile.set {l : Cards} {h : Heap} {i : Nat} (c) {v} (hv : Pile h v l)
    (hi : i ∉ l.map Prod.fst) : Pile (h.set i c) v l :=
  hv.keep (l := [(i, 0)]) (fun j c hj hc => by
    rw [List.getElem?_set_ne (by simp at hj; omega)]; exact hc)
    fun c hc h => hi (List.mem_map.mpr ⟨c, hc, by simpa using h⟩)

/-! ## The program -/

theorem deal_spec (k : Nat) (hk : k < 8) : ∀ (l : Cards) (h : Heap) (v : Val) (zs : Cards) (z : Val)
    (os : Cards) (o : Val) (t : Nat), Pile h v l → Pile h z zs → Pile h o os →
    ((l ++ zs ++ os).map Prod.fst).Nodup →
    Calls program 1 [v, .int k, z, o] ⟨h, t⟩ fun r s => ∃ id z' o', r = .vec id ∧
      s.heap[id]? = some [z', o'] ∧ Pile s.heap z' ((having k false l).reverse ++ zs) ∧
      Pile s.heap o' ((having k true l).reverse ++ os) ∧ Keeps l h s.heap ∧
      s.steps = t + 16 * l.length + 7 := by
  intro l
  induction l with
  | nil =>
    rintro h v zs z os o t rfl hz ho -
    enter
    have hk : Keeps [] h (h ++ [[z, o]]) := fun i c _ hc => BetterBound.keep hc _
    exact ⟨_, _, _, rfl, get_last, hz.keep hk (by simp), ho.keep hk (by simp), hk⟩
  | cons c l ih =>
    obtain ⟨i, a⟩ := c
    rintro h v zs z os o t ⟨rfl, ha, next, hi, hl⟩ hz ho hd
    have hd0 := hd
    simp only [List.cons_append, List.map_cons, List.nodup_cons, List.map_append, List.mem_append,
      not_or] at hd
    obtain ⟨⟨⟨hil, hiz⟩, hio⟩, hd⟩ := hd
    have hlt : i < h.length := (List.getElem?_eq_some_iff.mp hi).1
    have hnew (w) : (h.set i (card a w))[i]? = some (card a w) := by simp [hlt]
    have hkeep (w) {h'} (hh : Keeps l (h.set i (card a w)) h') : Keeps ((i, a) :: l) h h' := by
      intro j c hj hc
      simp only [List.map_cons, List.mem_cons, not_or] at hj
      exact hh j c hj.2 (by rw [List.getElem?_set_ne (by omega)]; exact hc)
    enter [hi, card_next ha, card_get ha hk, card_length ha, card_set]
    cases hb : digit k a with
    | true =>
      step
      refine ⟨by omega, (ih _ next zs z ((i, a) :: os) (.vec i) _ (hl.set _ hil) (hz.set _ hiz)
        ⟨rfl, ha, o, hnew o, ho.set _ hio⟩ (((List.perm_middle).map _).nodup_iff.mpr hd0)).mono ?_⟩
      rintro r s ⟨id, z', o', h1, h2, h3, h4, h5, h6⟩
      refine ⟨id, z', o', h1, h2, ?_, ?_, hkeep _ h5, by omega⟩
      · simpa [having, hb] using h3
      · simpa [having, hb] using h4
    | false =>
      step
      refine ⟨by omega, (ih _ next ((i, a) :: zs) (.vec i) os o _ (hl.set _ hil)
        ⟨rfl, ha, z, hnew z, hz.set _ hiz⟩ (ho.set _ hio)
        (((List.perm_middle.append_right os).map _).nodup_iff.mpr hd0)).mono ?_⟩
      rintro r s ⟨id, z', o', h1, h2, h3, h4, h5, h6⟩
      refine ⟨id, z', o', h1, h2, ?_, ?_, hkeep _ h5, by omega⟩
      · simpa [having, hb] using h3
      · simpa [having, hb] using h4

/-- Changes to some of the cards `l`, one after another. -/
theorem Keeps.trans {l m m' : Cards} {a b c : Heap} (h : Keeps m a b) (h' : Keeps m' b c)
    (hm : ∀ x ∈ m, x ∈ l) (hm' : ∀ x ∈ m', x ∈ l) : Keeps l a c := fun i d hi hd => by
  have sub {m : Cards} (hm : ∀ x ∈ m, x ∈ l) : i ∉ m.map Prod.fst := fun h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact hi (List.mem_map.mpr ⟨x, hm x hx, rfl⟩)
  exact h' i d (sub hm') (h i d (sub hm) hd)

/-- Two piles share no card. -/
def Apart (l l' : Cards) : Prop := ((l ++ l').map Prod.fst).Nodup

theorem Apart.not_mem {l l' : Cards} (h : Apart l l') : ∀ c ∈ l', c.1 ∉ l.map Prod.fst := by
  intro c hc hm
  rw [Apart, List.map_append, List.nodup_append] at h
  exact h.2.2 _ hm _ (List.mem_map.mpr ⟨c, hc, rfl⟩) rfl

theorem Apart.perm {l l' m m' : Cards} (h : Apart l l') (hp : (m ++ m').Perm (l ++ l')) :
    Apart m m' := (hp.map _).nodup_iff.mpr h

theorem deal_both_spec (k : Nat) (hk : k < 8) (l l' : Cards) (h : Heap) (v v' : Val) (t : Nat)
    (hv : Pile h v l) (hv' : Pile h v' l') (hd : Apart l l') :
    Calls program 2 [v, v', .int k] ⟨h, t⟩ fun r s => ∃ id z o, r = .vec id ∧
      s.heap[id]? = some [z, o] ∧ Pile s.heap z (having k false (l ++ l')).reverse ∧
      Pile s.heap o (having k true (l ++ l')).reverse ∧ Keeps (l ++ l') h s.heap ∧
      s.steps = t + 16 * (l ++ l').length + 24 := by
  enter
  refine (deal_spec k hk l h v [] (.bool false) [] (.bool false) _ hv rfl rfl ?_).mono ?_
  · rw [List.append_nil, List.append_nil]
    rw [Apart, List.map_append] at hd; exact (List.nodup_append.mp hd).1
  rintro _ ⟨h1, t1⟩ ⟨id, z, o, rfl, hid, hz, ho, hk1, ht⟩
  simp only [List.append_nil] at hz ho ht
  step [hid]
  refine (deal_spec k hk l' h1 v' _ z _ o _ (hv'.keep hk1 hd.not_mem) hz ho ?_).mono ?_
  · refine Apart.perm (l := l) (l' := l') hd ?_
    rw [List.append_assoc]
    refine ((((List.reverse_perm _).append (List.reverse_perm _)).trans (part_perm k l)).append_left
      l').trans List.perm_append_comm
  · rintro r s ⟨id', z', o', h2, h3, h4, h5, h6, h7⟩
    simp only [having_append, List.reverse_append, List.length_append]
    exact ⟨id', z', o', h2, h3, h4, h5, hk1.trans h6 (by simp +contextual) (by simp +contextual),
      by omega⟩

theorem deal_digits_spec (n : Nat) : ∀ (j k : Nat) (l l' : Cards) (h : Heap) (v v' : Val)
    (t : Nat), k + 2 * j = 6 → (l ++ l').length = n → Pile h v l → Pile h v' l' → Apart l l' →
    LowSorted k (l ++ l') →
    Calls program 3 [v, v', .int k] ⟨h, t⟩ fun r s => ∃ id z o m m', r = .vec id ∧
      s.heap[id]? = some [z, o] ∧ Pile s.heap z m ∧ Pile s.heap o m' ∧
      (m ++ m').Perm (l ++ l') ∧ LowSorted 8 (m ++ m') ∧
      Keeps (l ++ l') h s.heap ∧ s.steps ≤ t + (j + 1) * (32 * n + 81) := by
  intro j k l l' h v v' t hk hn hv hv' hd hs
  have hc1 : shorter k 6 ≤ 2 := shorter_le (by omega)
  have hc2 : longest k 1 (k + 1 : Nat) ≤ 2 := longest_le (by omega) (by omega) (by omega)
  enter
  refine (deal_both_spec k (by omega) l l' h v v' _ hv hv' hd).mono ?_
  rintro _ ⟨h1, t1⟩ ⟨id, z, o, rfl, hid, hz, ho, hk1, ht⟩
  step [hid]
  have hp : ((having k true (l ++ l')).reverse ++ (having k false (l ++ l')).reverse) =
      (part k (l ++ l')).reverse := by rw [part, List.reverse_append]
  have hp' : (part k (l ++ l')).reverse.Perm (l ++ l') := (List.reverse_perm _).trans (part_perm k _)
  refine (deal_both_spec (k + 1) (by omega) _ _ h1 o z _ ho hz (hd.perm (hp ▸ hp'))).mono ?_
  rintro _ ⟨h2, t2⟩ ⟨id, z', o', rfl, hid', hz', ho', hk2, ht'⟩
  rw [hp, having_reverse, List.reverse_reverse] at hz' ho'
  rw [hp, hp'.length_eq] at ht'
  have hq : (part (k + 1) (part k (l ++ l'))).Perm (l ++ l') :=
    (part_perm _ _).trans (part_perm _ _)
  have hs' := hs.part.part
  have hk3 : Keeps (l ++ l') h h2 :=
    hk1.trans hk2 (fun _ h => h) fun x hx => hp'.mem_iff.mp (hp ▸ hx)
  simp only at ht ht'
  step [hid']
  match j with
  | 0 =>
    obtain rfl : k = 6 := by omega
    exact ⟨id, z', o', _, _, rfl, hid', hz', ho', hq, hs', hk3, by omega⟩
  | j + 1 =>
    have hc3 : longest k 2 (k + 2 : Nat) ≤ 2 := longest_le (by omega) (by omega) (by omega)
    rw [ite_eq_right (by omega)]
    refine (deal_digits_spec n j (k + 2) _ _ h2 z' o' _ (by omega) (hq.length_eq.trans hn) hz' ho'
      (hd.perm hq) hs').mono ?_
    rintro r s ⟨id, z, o, m, m', h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨id, z, o, m, m', h3, h4, h5, h6, h7.trans hq, h8,
      hk3.trans h9 (fun _ h => h) fun x hx => hq.mem_iff.mp hx, ?_⟩
    have : (j + 1 + 1) * (32 * n + 81) = _ := Nat.succ_mul (j + 1) (32 * n + 81)
    omega

theorem Pile.lt {h : Heap} : ∀ {l : Cards} {v}, Pile h v l → ∀ c ∈ l, c.1 < h.length ∧ c.2 < 256
  | [], _, _ => by simp
  | (i, a) :: l, _, ⟨_, ha, _, hi, hl⟩ => by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨(List.getElem?_eq_some_iff.mp hi).1, ha⟩
    · exact hl.lt c hc

/-- The first `i` numbers of `x` go on cards. -/
theorem write_cards_spec (x : List Nat) (hx : Small x) : ∀ (i : Nat) (l : Cards) (h : Heap) (v : Val)
    (t : Nat), i ≤ x.length → h[0]? = some (nums x) → Pile h v l → 0 ∉ l.map Prod.fst →
    (l.map Prod.fst).Nodup →
    Calls program 0 [.vec 0, .int i, v] ⟨h, t⟩ fun r s => ∃ l', Pile s.heap r l' ∧
      s.heap[0]? = some (nums x) ∧ 0 ∉ l'.map Prod.fst ∧ (l'.map Prod.fst).Nodup ∧
      l'.map Prod.snd = x.take i ++ l.map Prod.snd ∧
      s.steps ≤ t + i * (36 + x.length.log2) + 5 := by
  intro i
  induction i with
  | zero =>
    intro l h v t _ h0 hv hz hd
    enter
    exact ⟨l, hv, h0, hz, hd, by simp, by omega⟩
  | succ i ih =>
    intro l h v t hi h0 hv hz hd
    have ha : x[i] < 256 := hx _ (List.getElem_mem _)
    have hget : (nums x)[i]? = some (.int x[i]) := by simp [nums, List.getElem?_eq_getElem (show i < x.length by omega)]
    have h1 : longest (i + 1 : Nat) 1 i ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have h2 : longest (x[i] : Nat) 256 (x[i] + 256 : Nat) ≤ 8 := longest_le (by omega) (by omega) (by omega)
    have hpos : h.length ≠ 0 := by intro h; simp [List.eq_nil_of_length_eq_zero h] at h0
    have hnew : h.length ∉ l.map Prod.fst := fun hm => by
      obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
      have := (hv.lt c hc).1; omega
    enter [h0, hget]
    have h3 : (toBits (x[i] + 256)).length = 9 := digits_length _ ha
    have hr : (i + 1) * (36 + x.length.log2) = i * (36 + x.length.log2) + (36 + x.length.log2) :=
      Nat.succ_mul ..
    have hk : Keeps [] h (h ++ [card x[i] v]) := fun _ _ _ hc => BetterBound.keep hc _
    refine ⟨by omega, (ih ((h.length, x[i]) :: l) (h ++ [card x[i] v]) (.vec h.length) _ (by omega)
      (BetterBound.keep h0 _) ⟨rfl, ha, v, get_last, hv.keep hk (by simp)⟩ ?_ ?_).mono ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨by omega, hz⟩
    · exact List.nodup_cons.mpr ⟨hnew, hd⟩
    · rintro r s ⟨l', h4, h5, h6, h7, h8, h9⟩
      refine ⟨l', h4, h5, h6, h7, ?_, by omega⟩
      rw [h8, List.take_add_one, List.getElem?_eq_getElem (show i < x.length by omega)]
      simp only [List.map_cons, Option.toList_some, List.append_assoc, List.cons_append, List.nil_append]

/-- The numbers of the pile `l` go in the places of `X`, which come after those of `W`. -/
theorem read_cards_spec (m : Nat) : ∀ (l : Cards) (W X R : List Nat) (h : Heap) (v : Val) (t : Nat),
    X.length = l.length → W.length + l.length ≤ m → h[0]? = some (nums (W ++ X ++ R)) →
    Pile h v l → 0 ∉ l.map Prod.fst → (l.map Prod.fst).Nodup →
    Calls program 4 [v, .vec 0, .int W.length] ⟨h, t⟩ fun r s =>
      r = .int (W.length + l.length : Nat) ∧ s.heap[0]? = some (nums (W ++ l.map Prod.snd ++ R)) ∧
        Keeps ((0, 0) :: l) h s.heap ∧ s.steps ≤ t + l.length * (26 + m.log2) + 3 := by
  intro l
  induction l with
  | nil =>
    rintro W X R h v t hX _ h0 rfl _ _
    obtain rfl := List.eq_nil_of_length_eq_zero hX
    enter
    exact ⟨h0, fun _ _ _ hc => hc, by omega⟩
  | cons c l ih =>
    obtain ⟨i, a⟩ := c
    rintro W X R h v t hX hm h0 ⟨rfl, ha, next, hi, hl⟩ hz hd
    obtain ⟨w, X, rfl⟩ := List.exists_cons_of_length_eq_add_one hX
    simp only [List.map_cons, List.mem_cons, not_or, List.nodup_cons, List.length_cons] at hz hd hX hm
    have hlt : i < h.length := (List.getElem?_eq_some_iff.mp hi).1
    have h1 : (h.set i (card a (.bool false)))[i]? = some (card a (.bool false)) := by simp [hlt]
    have h2 : (h.set i (card a (.bool false)))[0]? = some (nums (W ++ w :: X ++ R)) := by
      rw [List.getElem?_set_ne (by omega), h0]
    have h3 : (nums (W ++ w :: X ++ R)).set W.length (.int a) = nums (W ++ [a] ++ X ++ R) := by
      simp [nums]
    have h4 : ((toBits (a + 256)).set 8 false).length = 9 := by simp [digits_length a ha]
    have h5 : longest W.length 1 (W.length + 1 : Nat) ≤ m.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have hr : (l.length + 1) * (26 + m.log2) = l.length * (26 + m.log2) + (26 + m.log2) :=
      Nat.succ_mul ..
    have hpos : 0 < (h.set i (card a (.bool false))).length := by simp; omega
    enter [hi, card_next ha, card_length ha, card_set, h1, h2, h3, card_bools, digits_value a ha]
    refine ⟨by omega, by simp, ?_⟩
    have := ih (W ++ [a]) X R ((h.set i (card a (.bool false))).set 0 (nums (W ++ [a] ++ X ++ R)))
      next (t + 26 + longest W.length 1 (W.length + 1 : Nat)) (by omega) (by simp; omega)
      (by rw [List.getElem?_set_self hpos]) ((hl.set _ hd.1).set _ hz.2) hz.2 hd.2
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at this
    rw [h4, show ∀ u, t + (2 + (2 + (2 + (2 + (1 + (2 + (9 + (1 + (1 + (1 + (2 + (u + 1))))))))))))
      = t + 26 + u by omega]
    refine this.mono ?_
    rintro r s ⟨rfl, h6, h7, h8⟩
    refine ⟨by rw [Nat.add_assoc, Nat.add_comm 1], by simpa using h6, fun j c hj hc => ?_, by omega⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hj
    refine h7 j c (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hj.1, hj.2.2⟩) ?_
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hc

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (x : List Nat) (hx : Small x) : program.Answers (args x) fun d n =>
    Correct x d ∧ n ≤ x.length * (190 + 2 * x.length.log2) + 350 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_nats]
  enter
  refine (write_cards_spec x hx x.length [] [nums x] (.bool false) _ (Nat.le_refl _) rfl rfl
    (by simp) (by simp)).mono ?_
  rintro v ⟨h1, t1⟩ ⟨l, hv, h0, hz, hd, hl, ht⟩
  simp only [List.map_nil, List.append_nil, List.take_length] at hl h0 hv ht
  have hlen : l.length = x.length := by rw [← hl, List.length_map]
  step
  refine (deal_digits_spec x.length 3 0 l [] h1 v (.bool false) _ rfl (by simpa using hlen) hv rfl
    (by simpa [Apart] using hd) ?_).mono ?_
  · exact List.pairwise_of_forall fun a b => by simp [Nat.mod_one]
  rintro _ ⟨h2, t2⟩ ⟨id, z, o, m, m', rfl, hid, hz1, ho, hp, hs, hk, ht2⟩
  rw [List.append_nil] at hp hk
  have h20 := hk 0 _ hz h0
  have hzm : 0 ∉ (m ++ m').map Prod.fst := fun h => hz ((hp.map _).mem_iff.mp h)
  have hdm : Apart m m' := (hp.map _).nodup_iff.mpr hd
  have hdm' := hdm
  rw [List.map_append, List.mem_append, not_or] at hzm
  rw [Apart, List.map_append, List.nodup_append] at hdm'
  have hlm := hp.length_eq
  rw [List.length_append, hlen] at hlm
  step [hid]
  refine (read_cards_spec x.length m [] (x.take m.length) (x.drop m.length) h2 z _ (by simp; omega)
    (by simp; omega) (by simpa using h20) hz1 hzm.1 hdm'.1).mono ?_
  rintro _ ⟨h3, t3⟩ ⟨rfl, h30, hk3, ht3⟩
  step
  have hs : ((m ++ m').map Prod.snd).Pairwise (· ≤ ·) := by
    have small : ∀ c ∈ m ++ m', c.2 < 256 := fun c hc => (hv.lt c (hp.mem_iff.mp hc)).2
    refine List.pairwise_map.mpr (hs.imp_of_mem fun {a b} ha hb h => ?_)
    have := small a ha; have := small b hb
    omega
  have := read_cards_spec x.length m' (m.map Prod.snd) (x.drop m.length) [] h3 o
    (t3 + 3) (by simp; omega) (by simp; omega) (by simpa using h30)
    (ho.keep hk3 fun c hc => ?_) hzm.2 hdm'.2.1
  · rw [List.length_map] at this
    refine this.mono ?_
    rintro r ⟨h4, t4⟩ ⟨rfl, h40, -, ht4⟩
    step
    rw [List.append_nil, ← List.map_append] at h40
    refine ⟨.nums ((m ++ m').map Prod.snd), ⟨0, _, rfl, h40, showsAll_nats _ _⟩,
      ⟨_, rfl, hl ▸ hp.map _, hs⟩, ?_⟩
    have e1 := Nat.add_mul m.length m'.length (26 + x.length.log2)
    have e2 : x.length * (190 + 2 * x.length.log2) =
        x.length * (36 + x.length.log2) + 128 * x.length + x.length * (26 + x.length.log2) := by
      rw [Nat.mul_comm 128, ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
    rw [hlm] at e1
    simp only at ht2 ht3 ht4
    omega
  · simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun h => hzm.2 (List.mem_map.mpr ⟨c, hc, h⟩), hdm.not_mem c hc⟩

/-- Radix sort takes at most 212,259 steps on average. -/
theorem certificate : Certified problem program 212259 1 :=
  sizedBy.certify [350, 190] [0, 2] 1 0 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec (x.map Fin.val) (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (List.map Fin.val x).length = size x from List.length_map _] at h2
      refine le_trans h2 (le_of_eq ?_)
      simp only [Lists.polyAt, one_mul, add_zero]; ring⟩)
    (by decide +kernel)

end Submission
