import BetterBound.Machines.Numbers
/-!
# A new number costs its digits

A number that a program did not get with its input, and that is not written in its text, has to be
made, and making it costs at least one step for each of its binary digits after the first. This holds
for every program, however it works. `sums_slow` draws the consequence that matters for comparing
machines: a word RAM adds two words in one instruction, and no program of our language can do it for
less than about as many steps as a word has digits, not even when it adds many pairs.
-/
namespace BetterBound.Machines

/-- The binary digits after the first. -/
def digitCost (l : List Int) : Nat := (l.map fun z => z.natAbs.log2).sum

theorem digitCost_append (a b : List Int) : digitCost (a ++ b) = digitCost a + digitCost b := by
  simp [digitCost]

/-- If `v` is a number, it is one of `K`. -/
def Val.In (K : Int → Prop) : Val → Prop
  | .int z => K z
  | _ => True

/-- All numbers in the heap are in `K`, and so are the lengths of all vectors. -/
def HeapIn (K : Int → Prop) (H : Heap) : Prop :=
  ∀ cells ∈ H, K cells.length ∧ ∀ v ∈ cells, Val.In K v

mutual
/-- All numbers written in the expression are in `K`. -/
def ExprIn (K : Int → Prop) : Expr → Prop
  | .int n => K n
  | .bool _ | .var _ => True
  | .op _ es | .call _ es | .begin es => ExprsIn K es
  | .ite c t e => ExprIn K c ∧ ExprIn K t ∧ ExprIn K e
  | .ifThen c t => ExprIn K c ∧ ExprIn K t
  | .bind _ e b => ExprIn K e ∧ ExprIn K b
def ExprsIn (K : Int → Prop) : List Expr → Prop
  | [] => True
  | e :: es => ExprIn K e ∧ ExprsIn K es
end

def ProgramIn (K : Int → Prop) (p : Program) : Prop := ∀ f ∈ p, ExprIn K f.body

theorem Val.In.mono {K K' : Int → Prop} (h : ∀ z, K z → K' z) {v : Val} (hv : Val.In K v) :
    Val.In K' v := by cases v <;> simp only [Val.In] at *; exact h _ hv

theorem HeapIn.mono {K K' : Int → Prop} (h : ∀ z, K z → K' z) {H : Heap} (hH : HeapIn K H) :
    HeapIn K' H := fun cells hc => ⟨h _ (hH cells hc).1, fun v hv => ((hH cells hc).2 v hv).mono h⟩

mutual
theorem ExprIn.mono {K K' : Int → Prop} (h : ∀ z, K z → K' z) : ∀ e, ExprIn K e → ExprIn K' e
  | .int n, hn => by simp only [ExprIn] at *; exact h _ hn
  | .bool _, _ | .var _, _ => by simp [ExprIn]
  | .op _ es, hn | .call _ es, hn | .begin es, hn => by
    simp only [ExprIn] at *; exact ExprsIn.mono h es hn
  | .ite c t e, hn => by
    simp only [ExprIn] at *; exact ⟨ExprIn.mono h c hn.1, ExprIn.mono h t hn.2.1, ExprIn.mono h e hn.2.2⟩
  | .ifThen c t, hn => by simp only [ExprIn] at *; exact ⟨ExprIn.mono h c hn.1, ExprIn.mono h t hn.2⟩
  | .bind _ e b, hn => by simp only [ExprIn] at *; exact ⟨ExprIn.mono h e hn.1, ExprIn.mono h b hn.2⟩
theorem ExprsIn.mono {K K' : Int → Prop} (h : ∀ z, K z → K' z) : ∀ es, ExprsIn K es → ExprsIn K' es
  | [], _ => by simp [ExprsIn]
  | e :: es, hn => by
    simp only [ExprsIn] at *; exact ⟨ExprIn.mono h e hn.1, ExprsIn.mono h es hn.2⟩
end

/-- The numbers of `K`, and the ones in the list. -/
def Plus (K : Int → Prop) (L : List Int) (z : Int) : Prop := K z ∨ z ∈ L

theorem plus_mono {K : Int → Prop} {L : List Int} : ∀ z, K z → Plus K L z := fun _ => .inl
theorem plus_plus {K : Int → Prop} {L L' : List Int} : ∀ z, Plus (Plus K L) L' z → Plus K (L ++ L') z := by
  intro z h
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (List.mem_append_left _ h)
  · exact .inr (List.mem_append_right _ h)

/-- From `s` to `t` the numbers `L` were made, and paid for. All numbers in the values `vs` and in the
heap are now in `K` or in `L`. -/
def Paid (K : Int → Prop) (s t : State) (vs : List Val) : Prop :=
  ∃ L, s.steps + digitCost L ≤ t.steps ∧ (∀ v ∈ vs, Val.In (Plus K L) v) ∧ HeapIn (Plus K L) t.heap

theorem log2_ofBits (l : List Bool) : (ofBits l).log2 ≤ l.length := by
  have h : ofBits l < 2 ^ l.length := by
    induction l with
    | nil => simp [ofBits]
    | cons b l ih => cases b <;> simp [ofBits, Nat.pow_succ] <;> omega
  by_cases h0 : ofBits l = 0
  · rw [h0]; exact Nat.zero_le _
  · exact Nat.le_of_lt ((Nat.log2_lt h0).mpr h)

theorem paid_same {K : Int → Prop} {s t : State} {vs : List Val} (h : s.steps ≤ t.steps)
    (hv : ∀ v ∈ vs, Val.In K v) (hH : HeapIn K t.heap) : Paid K s t vs :=
  ⟨[], by simpa [digitCost] using h, fun v h => (hv v h).mono plus_mono, hH.mono plus_mono⟩

theorem paid_one {K : Int → Prop} {s t : State} {z : Int} (h : s.steps + z.natAbs.log2 ≤ t.steps)
    (hH : HeapIn K t.heap) : Paid K s t [.int z] :=
  ⟨[z], by simpa [digitCost] using h, by simp [Val.In, Plus], hH.mono plus_mono⟩

theorem paid_new {K : Int → Prop} {s : State} {cells : List Val} (h : ∀ v ∈ cells, Val.In K v)
    (hH : HeapIn K s.heap) : Paid K s (s.new cells).2 [(s.new cells).1] := by
  refine ⟨[(cells.length : Int)], ?_, by simp [State.new, Val.In], ?_⟩
  · have := Nat.log2_le_self cells.length
    simp only [digitCost, State.new, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.natAbs_natCast]
    omega
  · intro c hc
    simp only [State.new, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact (hH.mono plus_mono) c hc
    · exact ⟨.inr (by simp), fun v hv => (h v hv).mono plus_mono⟩

/-- An operation pays for the number it makes. -/
theorem paid_run {K : Int → Prop} {o : Op} {vs : List Val} {s t : State} {v : Val}
    (h : o.run vs s = some (v, t)) (hv : ∀ v ∈ vs, Val.In K v) (hH : HeapIn K s.heap) :
    Paid K s t [v] := by
  have hget {id : Nat} {cells : List Val} (h : s.heap[id]? = some cells) := hH cells (List.mem_of_getElem? h)
  unfold Op.run at h
  split at h <;> (try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h)
  · next a b => cases h; exact paid_one (by simp only [State.pay, longest]; have := log2_mono (Nat.le_max_right (max a.natAbs b.natAbs) (a + b).natAbs); omega) hH
  · next a b => cases h; exact paid_one (by simp only [State.pay, longest]; have := log2_mono (Nat.le_max_right (max a.natAbs b.natAbs) (a - b).natAbs); omega) hH
  · cases h; exact paid_same (Nat.le_add_right _ _) (by simp [Val.In]) hH
  · cases h; exact paid_same (Nat.le_add_right _ _) (by simp [Val.In]) hH
  · next n w =>
    split at h
    · cases h
      exact paid_new (fun v hv' => by rw [List.eq_of_mem_replicate hv']; exact hv w (by simp)) hH
    · cases h
  · cases h; exact paid_new hv hH
  · obtain ⟨cells, h1, h2⟩ := h
    split at h2
    · simp only [Option.bind_eq_some_iff] at h2
      obtain ⟨w, h2, h3⟩ := h2
      cases h3
      exact paid_same (Nat.le_refl _) (by simpa using (hget h1).2 _ (List.mem_of_getElem? h2)) hH
    · cases h2
  · next id i w =>
    obtain ⟨cells, h1, h2⟩ := h
    split at h2
    · cases h2
      refine paid_same (Nat.le_refl _) (by simp [Val.In]) fun c hc => ?_
      rcases List.mem_or_eq_of_mem_set hc with hc | rfl
      · exact hH c hc
      · refine ⟨by rw [List.length_set]; exact (hget h1).1, fun v hv' => ?_⟩
        rcases List.mem_or_eq_of_mem_set hv' with hv' | rfl
        · exact (hget h1).2 v hv'
        · exact hv v (by simp)
    · cases h2
  · obtain ⟨cells, h1, h2⟩ := h
    cases h2
    exact paid_same (Nat.le_refl _) (by simpa [Val.In] using (hget h1).1) hH
  · obtain ⟨cells, h1, bs, h2, h3⟩ := h
    cases h3
    exact paid_one (by simpa [State.pay] using log2_ofBits bs) hH
  · split at h
    · cases h
      exact paid_new (fun v hv' => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hv'; trivial) hH
    · cases h
  · cases h

theorem Paid.trans {K : Int → Prop} {s t u : State} {vs ws xs : List Val} (h : Paid K s t vs)
    (h' : ∀ L, (∀ v ∈ vs, Val.In (Plus K L) v) → HeapIn (Plus K L) t.heap → Paid (Plus K L) t u ws)
    (hx : ∀ v ∈ xs, v ∈ vs ∨ v ∈ ws) : Paid K s u xs := by
  obtain ⟨L, h1, h2, h3⟩ := h
  obtain ⟨L', h4, h5, h6⟩ := h' L h2 h3
  refine ⟨L ++ L', by rw [digitCost_append]; omega, fun v hv => ?_, h6.mono plus_plus⟩
  rcases hx v hv with hv | hv
  · exact (h2 v hv).mono fun z hz => hz.imp id (List.mem_append_left _)
  · exact (h5 v hv).mono plus_plus

theorem paid_all {K : Int → Prop} {ev : Expr → State → Option (Val × State)}
    (hev : ∀ (K' : Int → Prop) e s v t, (∀ z, K z → K' z) → ev e s = some (v, t) → ExprIn K' e →
      HeapIn K' s.heap → Paid K' s t [v]) :
    ∀ es K' s vs t, (∀ z, K z → K' z) → evalAll ev es s = some (vs, t) → ExprsIn K' es →
      HeapIn K' s.heap → Paid K' s t vs
  | [], K', s, vs, t, _, h, _, hH => by cases h; exact paid_same (Nat.le_refl _) (by simp) hH
  | e :: es, K', s, vs, t, hK, h, he, hH => by
    simp only [evalAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, s1⟩, h1, ⟨b, s2⟩, h2, h3⟩ := h
    cases h3
    simp only [ExprsIn] at he
    refine (hev K' _ _ _ _ hK h1 he.1 hH).trans (ws := b) (fun L _ h4 => ?_) (by simp)
    exact paid_all hev es _ _ _ _ (fun z hz => plus_mono z (hK z hz)) h2
      (ExprsIn.mono plus_mono _ he.2) h4

theorem Paid.pay {K : Int → Prop} {s t : State} {vs : List Val} (h : Paid K s t vs) (k : Nat) :
    Paid K s (t.pay k) vs := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, by simp only [State.pay]; omega, h2, h3⟩

theorem Paid.of_pay {K : Int → Prop} {s t : State} {vs : List Val} {k : Nat}
    (h : Paid K (s.pay k) t vs) : Paid K s t vs := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, by simp only [State.pay] at h1; omega, h2, h3⟩

/-- **Every number that a run makes is paid for with its digits.** -/
theorem paid_eval {p : Program} : ∀ n (K : Int → Prop) env e s v t, ProgramIn K p → ExprIn K e →
    (∀ v ∈ env, Val.In K v) → HeapIn K s.heap → eval p n env e s = some (v, t) → Paid K s t [v] := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp [eval] at h
  | succ n ih =>
    intro K env e s v t hp he henv hH h
    have hev : ∀ (K' : Int → Prop) e s v t, (∀ z, K z → K' z) → eval p n env e s = some (v, t) →
        ExprIn K' e → HeapIn K' s.heap → Paid K' s t [v] := fun K' e s v t hK h he hH =>
      ih K' env e s v t (fun f hf => ExprIn.mono hK _ (hp f hf)) he (fun v hv => (henv v hv).mono hK) hH h
    have hus : ∀ (K' : Int → Prop) e s v t, (∀ z, K z → K' z) →
        used (eval p n env) e s = some (v, t) → ExprIn K' e → HeapIn K' s.heap → Paid K' s t [v] := by
      intro K' e s v t hK h he hH
      simp only [used, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, s1⟩, h1, h2⟩ := h
      cases h2
      exact (hev K' _ _ _ _ hK h1 he hH).pay _
    have refl : ∀ z, K z → K z := fun _ => id
    rw [eval.eq_def] at h
    cases e <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h <;>
      simp only [ExprIn] at he
    case int => cases h; exact paid_same (Nat.le_refl _) (by simpa [Val.In] using he) hH
    case bool => cases h; exact paid_same (Nat.le_refl _) (by simp [Val.In]) hH
    case var =>
      obtain ⟨w, h1, h⟩ := h; cases h
      exact paid_same (Nat.le_add_right _ _) (by simpa using henv _ (List.mem_of_getElem? h1)) hH
    case op =>
      obtain ⟨⟨vs, s1⟩, h1, h2⟩ := h
      exact (paid_all hus _ K _ _ _ refl h1 he hH).of_pay.trans
        (fun L h3 h4 => paid_run h2 h3 h4) (by simp)
    case call =>
      obtain ⟨⟨vs, s1⟩, h1, g, h2, h3⟩ := h
      dsimp only at h3
      split at h3
      · exact (paid_all hus _ K _ _ _ refl h1 he hH).trans (fun L h4 h5 =>
          ih _ vs _ _ _ _ (fun f hf => ExprIn.mono plus_mono _ (hp f hf))
            (ExprIn.mono plus_mono _ (hp g (List.mem_of_getElem? h2))) h4 h5 h3) (by simp)
      · cases h3
    case ite =>
      obtain ⟨⟨w, s1⟩, h1, h2⟩ := h
      dsimp only at h2
      refine (hus K _ _ _ _ refl h1 he.1 hH).of_pay.trans (ws := [v]) (fun L _ h4 => ?_) (by simp)
      split at h2
      · exact hev _ _ _ _ _ plus_mono h2 (ExprIn.mono plus_mono _ he.2.2) h4
      · exact hev _ _ _ _ _ plus_mono h2 (ExprIn.mono plus_mono _ he.2.1) h4
    case ifThen =>
      obtain ⟨⟨w, s1⟩, h1, h2⟩ := h
      dsimp only at h2
      refine (hus K _ _ _ _ refl h1 he.1 hH).of_pay.trans (ws := [v]) (fun L _ h4 => ?_) (by simp)
      split at h2
      · cases h2; exact paid_same (Nat.le_refl _) (by simp [Val.In]) h4
      · exact hev _ _ _ _ _ plus_mono h2 (ExprIn.mono plus_mono _ he.2) h4
    case bind =>
      obtain ⟨⟨w, s1⟩, h1, h2⟩ := h
      exact (hev K _ _ _ _ refl h1 he.1 hH).trans (fun L h3 h4 =>
        ih _ _ _ _ _ _ (fun f hf => ExprIn.mono plus_mono _ (hp f hf)) (ExprIn.mono plus_mono _ he.2)
          (fun v hv => by
            rcases List.mem_append.mp hv with hv | hv
            · exact (henv v hv).mono plus_mono
            · exact h3 v hv) h4 h2) (by simp)
    case begin =>
      obtain ⟨⟨vs, s1⟩, h1, w, h2, h3⟩ := h
      cases h3
      obtain ⟨L, h4, h5, h6⟩ := paid_all hev _ K _ _ _ refl h1 he hH
      exact ⟨L, h4, by simpa using h5 _ (List.mem_of_getLast? h2), h6⟩

/-! ## Programs and their answers -/

mutual
/-- Whether the number `z` is somewhere in a value. -/
def _root_.BetterBound.Data.Has (z : Int) : Data → Prop
  | .int n => n = z
  | .bool _ => False
  | .vec ds => HasOne z ds
def HasOne (z : Int) : List Data → Prop
  | [] => False
  | d :: ds => d.Has z ∨ HasOne z ds
end

mutual
/-- All numbers in a value are in `K`, and so are the lengths of its vectors. -/
def DataIn (K : Int → Prop) : Data → Prop
  | .int n => K n
  | .bool _ => True
  | .vec ds => K ds.length ∧ DatasIn K ds
def DatasIn (K : Int → Prop) : List Data → Prop
  | [] => True
  | d :: ds => DataIn K d ∧ DatasIn K ds
end

mutual
theorem put_in {K : Int → Prop} : ∀ (d : Data) (H : Heap), DataIn K d → HeapIn K H →
    Val.In K (d.put H).1 ∧ HeapIn K (d.put H).2
  | .int n, H, hd, hH => by simp only [DataIn] at hd; exact ⟨hd, hH⟩
  | .bool _, H, _, hH => ⟨trivial, hH⟩
  | .vec ds, H, hd, hH => by
    simp only [DataIn] at hd
    obtain ⟨h1, h2⟩ := putAll_in ds H hd.2 hH
    refine ⟨trivial, fun c hc => ?_⟩
    simp only [Data.put, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact h2 c hc
    · exact ⟨by rw [(putAll_spec ds H).2.length]; exact hd.1, h1⟩
theorem putAll_in {K : Int → Prop} : ∀ (ds : List Data) (H : Heap), DatasIn K ds → HeapIn K H →
    (∀ v ∈ (putAll ds H).1, Val.In K v) ∧ HeapIn K (putAll ds H).2
  | [], H, _, hH => ⟨by simp [putAll], hH⟩
  | d :: ds, H, hd, hH => by
    simp only [DatasIn] at hd
    obtain ⟨h1, h2⟩ := put_in d H hd.1 hH
    obtain ⟨h3, h4⟩ := putAll_in ds _ hd.2 h2
    exact ⟨by simp only [putAll, List.mem_cons, forall_eq_or_imp]; exact ⟨h1, h3⟩, h4⟩
end

mutual
theorem shows_has {K : Int → Prop} {H : Heap} (hH : HeapIn K H) {z : Int} : ∀ (d : Data) (v : Val),
    Shows H v d → Val.In K v → d.Has z → K z
  | .int n, v, h1, h2, h3 => by
    simp only [Shows] at h1; simp only [Data.Has] at h3; subst h1 h3; exact h2
  | .bool _, _, _, _, h3 => by simp [Data.Has] at h3
  | .vec ds, v, h1, _, h3 => by
    simp only [Shows] at h1; simp only [Data.Has] at h3
    obtain ⟨id, cells, rfl, h4, h5⟩ := h1
    exact showsAll_has hH ds cells h5 (hH cells (List.mem_of_getElem? h4)).2 h3
theorem showsAll_has {K : Int → Prop} {H : Heap} (hH : HeapIn K H) {z : Int} :
    ∀ (ds : List Data) (vs : List Val), ShowsAll H vs ds → (∀ v ∈ vs, Val.In K v) → HasOne z ds → K z
  | [], _, _, _, h3 => by simp [HasOne] at h3
  | d :: ds, vs, h1, h2, h3 => by
    obtain ⟨v, ws, rfl, h4, h5⟩ := showsAll_cons.mp h1
    simp only [HasOne] at h3
    rcases h3 with h3 | h3
    · exact shows_has hH d v h4 (h2 v (by simp)) h3
    · exact showsAll_has hH ds ws h5 (fun v hv => h2 v (by simp [hv])) h3
end

theorem digitCost_erase {L : List Int} {z : Int} (h : z ∈ L) :
    digitCost L = z.natAbs.log2 + digitCost (L.erase z) := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    by_cases ha : a = z
    · subst ha; simp [digitCost]
    · have := ih (by simpa [Ne.symm ha] using h)
      rw [List.erase_cons_tail (by simpa using ha)]
      simp only [digitCost, List.map_cons, List.sum_cons] at this ⊢; omega

theorem digitCost_le {zs : List Int} (hd : zs.Nodup) : ∀ {L : List Int}, (∀ z ∈ zs, z ∈ L) →
    digitCost zs ≤ digitCost L := by
  induction zs with
  | nil => intro L _; simp [digitCost]
  | cons z zs ih =>
    intro L h
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hd
    rw [digitCost_erase (h z (by simp))]
    have := ih h2 (L := L.erase z) fun a ha =>
      (List.mem_erase_of_ne (by rintro rfl; exact h1 ha)).mpr (h a (by simp [ha]))
    simp only [digitCost, List.map_cons, List.sum_cons] at this ⊢; omega

/-- **New numbers have to be paid for.** Let `K` hold all numbers of the input, the lengths of its
vectors, and all numbers written in the program. If the answer has the numbers `zs` in it, all
different and none of them in `K`, then the program takes at least as many steps as these numbers
have binary digits after their first ones. -/
theorem new_numbers {p : Program} {args : List Data} {K : Int → Prop} (hp : ProgramIn K p)
    (ha : DatasIn K args) {zs : List Int} (hd : zs.Nodup) (hz : ∀ z ∈ zs, ¬ K z) {T : Nat}
    (h : p.Answers args fun d n => (∀ z ∈ zs, d.Has z) ∧ n ≤ T) : digitCost zs ≤ T := by
  obtain ⟨h1, h2⟩ := putAll_in args [] ha (by simp [HeapIn])
  obtain ⟨g, h3, -, n, v, t, h4, d, h5, h6, h7⟩ := h
  obtain ⟨L, h8, h9, h10⟩ := paid_eval n K _ _ _ _ _ hp (hp g (List.mem_of_getElem? h3)) h1 h2 h4
  refine Nat.le_trans (digitCost_le hd fun z hz' => ?_) (Nat.le_trans (by simpa using h8) h7)
  rcases shows_has h10 d v h5 (h9 v (by simp)) (h6 z hz') with h | h
  · exact absurd h (hz z hz')
  · exact h

/-! ## Adding pairs of words -/

/-- The numbers below `2 ^ w`. -/
def Below (w : Nat) (z : Int) : Prop := z.natAbs < 2 ^ w

theorem Below.mono {v w : Nat} (h : v ≤ w) (z : Int) (hz : Below v z) : Below w z :=
  Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) h)

mutual
theorem expr_below : ∀ e : Expr, ∃ w, ExprIn (Below w) e
  | .int n => ⟨n.natAbs, by simp only [ExprIn, Below]; exact Nat.lt_two_pow_self⟩
  | .bool _ | .var _ => ⟨0, by simp [ExprIn]⟩
  | .op _ es | .call _ es | .begin es => by
    obtain ⟨w, h⟩ := exprs_below es; exact ⟨w, by simpa only [ExprIn] using h⟩
  | .ite c t e => by
    obtain ⟨u, h1⟩ := expr_below c
    obtain ⟨v, h2⟩ := expr_below t
    obtain ⟨w, h3⟩ := expr_below e
    exact ⟨u + v + w, by
      simp only [ExprIn]
      exact ⟨h1.mono (Below.mono (by omega)), h2.mono (Below.mono (by omega)),
        h3.mono (Below.mono (by omega))⟩⟩
  | .ifThen c t => by
    obtain ⟨u, h1⟩ := expr_below c
    obtain ⟨v, h2⟩ := expr_below t
    exact ⟨u + v, by
      simp only [ExprIn]; exact ⟨h1.mono (Below.mono (by omega)), h2.mono (Below.mono (by omega))⟩⟩
  | .bind _ e b => by
    obtain ⟨u, h1⟩ := expr_below e
    obtain ⟨v, h2⟩ := expr_below b
    exact ⟨u + v, by
      simp only [ExprIn]; exact ⟨h1.mono (Below.mono (by omega)), h2.mono (Below.mono (by omega))⟩⟩
theorem exprs_below : ∀ es : List Expr, ∃ w, ExprsIn (Below w) es
  | [] => ⟨0, by simp [ExprsIn]⟩
  | e :: es => by
    obtain ⟨u, h1⟩ := expr_below e
    obtain ⟨v, h2⟩ := exprs_below es
    exact ⟨u + v, by
      simp only [ExprsIn]; exact ⟨h1.mono (Below.mono (by omega)), h2.mono (Below.mono (by omega))⟩⟩
end

theorem program_below (p : Program) : ∃ w, ProgramIn (Below w) p := by
  induction p with
  | nil => exact ⟨0, by simp [ProgramIn]⟩
  | cons f p ih =>
    obtain ⟨u, h1⟩ := expr_below f.body
    obtain ⟨v, h2⟩ := ih
    refine ⟨u + v, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h1.mono (Below.mono (by omega))
    · exact (h2 g hg).mono (Below.mono (by omega))

/-- The pairs `(a, b)` whose sums are `2 ^ (w + 1) - 2 * i - 2`, for `i` below `n`. -/
def hard (w n : Nat) : List Nat := (List.range n).map fun i => 2 ^ w - 1 - i

theorem hard_in {w n : Nat} (hn : 2 * n ≤ 2 ^ w) : DataIn (Below w) (.nums (hard w n)) := by
  have hp := Nat.two_pow_pos w
  have : ∀ l : List Nat, (∀ a ∈ l, a < 2 ^ w) →
      DatasIn (Below w) (l.map fun n : Nat => .int n) := by
    intro l
    induction l with
    | nil => simp [DatasIn]
    | cons a l ih =>
      intro h
      simp only [List.map_cons, DatasIn, DataIn, Below]
      exact ⟨by simpa using h a (by simp), ih fun b hb => h b (by simp [hb])⟩
  simp only [DataIn, Below]
  refine ⟨by simp [hard]; omega, this _ fun a ha => ?_⟩
  simp only [hard, List.mem_map, List.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha; omega

/-- **No program of our language adds pairs of words faster than about one step per digit.** For each
program there is a `w₀` such that for all `w` from there on and all `n` up to `2 ^ w / 2` there are two
vectors of `n` numbers with at most `w` binary digits for which this holds: if the answer has the `n`
sums in it as numbers, wherever they are, then the program takes at least `n * w` steps. -/
theorem sums_slow (p : Program) : ∃ w₀, ∀ w n, w₀ ≤ w → 2 * n ≤ 2 ^ w → ∃ x y : List Nat,
    x.length = n ∧ y.length = n ∧ (∀ a ∈ x ++ y, a < 2 ^ w) ∧
    ∀ T, p.Answers [.nums x, .nums y]
      (fun d t => (∀ (i a b : Nat), x[i]? = some a → y[i]? = some b → d.Has (a + b : Nat)) ∧ t ≤ T) →
      n * w ≤ T := by
  obtain ⟨w₀, hp⟩ := program_below p
  refine ⟨w₀, fun w n hw hn => ⟨hard w n, hard w n, by simp [hard], by simp [hard], ?_, fun T h => ?_⟩⟩
  · have hp := Nat.two_pow_pos w
    intro a ha
    simp only [hard, List.mem_append, List.mem_map, List.mem_range, or_self] at ha
    obtain ⟨i, hi, rfl⟩ := ha; omega
  have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := Nat.pow_succ'
  let zs : List Int := (List.range n).map fun i => ((2 ^ (w + 1) - 2 - 2 * i : Nat) : Int)
  have hlog : ∀ i, i < n → w ≤ (2 ^ (w + 1) - 2 - 2 * i : Nat).log2 := fun i hi =>
    (Nat.le_log2 (by have := Nat.two_pow_pos w; omega)).mpr (by omega)
  have h1 : n * w ≤ digitCost zs := by
    have : ∀ l : List Nat, (∀ i ∈ l, i < n) → l.length * w ≤
        digitCost (l.map fun i => ((2 ^ (w + 1) - 2 - 2 * i : Nat) : Int)) := by
      intro l
      induction l with
      | nil => simp [digitCost]
      | cons a l ih =>
        intro hl
        have h2 := ih fun i hi => hl i (by simp [hi])
        have h3 := hlog a (hl a (by simp))
        rw [List.length_cons, Nat.succ_mul]
        simp only [digitCost, List.map_cons, List.sum_cons, Int.natAbs_natCast] at h2 ⊢
        omega
    simpa using this (List.range n) (by simp)
  refine Nat.le_trans h1 (new_numbers (K := Below w)
    (fun f hf => (hp f hf).mono (Below.mono hw)) ?_ ?_ ?_ (Calls.mono h fun _ _ ⟨d, h2, h3⟩ => ⟨d, h2, ?_, h3.2⟩))
  · simp only [DatasIn]; exact ⟨hard_in hn, hard_in hn, trivial⟩
  · rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := n))
    intro i j hi hj hij
    rw [List.mem_range] at hi hj
    rw [Ne, Int.natCast_inj]; omega
  · intro z hz
    simp only [zs, List.mem_map, List.mem_range] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    simp only [Below, Int.natAbs_natCast]; omega
  · intro z hz
    simp only [zs, List.mem_map, List.mem_range] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    have h4 : (hard w n)[i]? = some (2 ^ w - 1 - i) := by simp [hard, hi]
    have := h3.1 i _ _ h4 h4
    rwa [show 2 ^ w - 1 - i + (2 ^ w - 1 - i) = 2 ^ (w + 1) - 2 - 2 * i by omega] at this

end BetterBound.Machines
