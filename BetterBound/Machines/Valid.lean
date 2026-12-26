import BetterBound.Machines.Build
/-!
# Programs put together from fixed and made parts

A program that copies a machine has a fixed part, such as the arithmetic, and a part that is made
from the machine. `valid_append` says that the whole keeps to the rules of the language. The fixed
part is checked by running the check, and the other part by the lemmas about `Fine`.
-/
namespace BetterBound.Machines

/-- Nothing in `g` but procedures that give a value and write to nothing. -/
def Clean (g : List Info) : Prop := ∀ i ∈ g, i = ⟨true, false⟩

theorem Clean.get {g : List Info} (h : Clean g) (f : Nat) :
    (g[f]?.map (·.value)).getD true = true ∧ (g[f]?.map (·.writes)).getD false = false := by
  cases h1 : g[f]? with
  | none => simp
  | some i => obtain rfl := h i (List.mem_of_getElem? h1); simp

mutual
theorem value_clean {g : List Info} (h : Clean g) : ∀ e : Expr, e.value g = e.value []
  | .int _ | .bool _ | .var _ | .ifThen _ _ => by simp [Expr.value]
  | .op o _ => by cases o <;> simp [Expr.value]
  | .call f _ => by simp [Expr.value, (h.get f).1]
  | .ite _ t e => by simp [Expr.value, value_clean h t, value_clean h e]
  | .bind _ _ b => by simp [Expr.value, value_clean h b]
  | .begin es => by simp [Expr.value, lastValue_clean h es]
theorem lastValue_clean {g : List Info} (h : Clean g) : ∀ es, lastValue g es = lastValue [] es
  | [] => rfl
  | [e] => by simp [lastValue, value_clean h e]
  | _ :: e :: es => by simp [lastValue, lastValue_clean h (e :: es)]
end

mutual
theorem writes_clean {g : List Info} (h : Clean g) : ∀ e : Expr, e.writes g = e.writes []
  | .int _ | .bool _ | .var _ => by simp [Expr.writes]
  | .op o es => by cases o <;> simp [Expr.writes, anyWrites_clean h es]
  | .call f es => by simp [Expr.writes, (h.get f).2, anyWrites_clean h es]
  | .ite c t e => by simp [Expr.writes, writes_clean h c, writes_clean h t, writes_clean h e]
  | .ifThen c t => by simp [Expr.writes, writes_clean h c, writes_clean h t]
  | .bind _ e b => by simp [Expr.writes, writes_clean h e, writes_clean h b]
  | .begin es => by simp [Expr.writes, anyWrites_clean h es]
theorem anyWrites_clean {g : List Info} (h : Clean g) : ∀ es, anyWrites g es = anyWrites [] es
  | [] => rfl
  | e :: es => by simp [anyWrites, writes_clean h e, anyWrites_clean h es]
end

/-- The names and the parameters of the procedures. -/
def sig (p : Program) : List (String × List String) := p.map fun f => (f.name, f.params)

theorem sig_get {p q : Program} (h : sig p = sig q) (f : Nat) :
    p[f]?.map (·.params.length) = q[f]?.map (·.params.length) := by
  have := congrArg (fun l => l[f]?.map (·.2.length)) h
  simpa [sig, Function.comp_def] using this

theorem sig_names {p q : Program} (h : sig p = sig q) : p.map (·.name) = q.map (·.name) := by
  have := congrArg (List.map (·.1)) h
  simpa [sig, Function.comp_def] using this

mutual
theorem ok_clean {p q : Program} (hs : sig p = sig q) {g : List Info} (hg : Clean g) (self : Nat) :
    ∀ (e : Expr) (names last), e.ok p g self names last = e.ok q [] self names last
  | .int _, _, _ | .bool _, _, _ | .var _, _, _ => by simp [Expr.ok]
  | .op _ es, names, _ => by simp [Expr.ok, argsOk_clean hs hg self es names]
  | .call f es, names, _ => by simp [Expr.ok, argsOk_clean hs hg self es names, sig_get hs f]
  | .ite c t e, names, last => by
    simp [Expr.ok, value_clean hg c, ok_clean hs hg self c, ok_clean hs hg self t, ok_clean hs hg self e]
  | .ifThen c t, names, last => by
    simp [Expr.ok, value_clean hg c, ok_clean hs hg self c, ok_clean hs hg self t]
  | .bind _ e b, names, last => by
    simp only [Expr.ok, value_clean hg e, ok_clean hs hg self e, ok_clean hs hg self b, sig_names hs]
  | .begin es, names, last => by simp [Expr.ok, formsOk_clean hs hg self es]
theorem argsOk_clean {p q : Program} (hs : sig p = sig q) {g : List Info} (hg : Clean g) (self : Nat) :
    ∀ (es : List Expr) (names), argsOk p g self names es = argsOk q [] self names es
  | [], _ => rfl
  | e :: es, names => by
    simp [argsOk, value_clean hg e, writes_clean hg e, ok_clean hs hg self e, argsOk_clean hs hg self es]
theorem formsOk_clean {p q : Program} (hs : sig p = sig q) {g : List Info} (hg : Clean g) (self : Nat) :
    ∀ (es : List Expr) (names last), formsOk p g self names last es = formsOk q [] self names last es
  | [], _, _ => rfl
  | [e], _, _ => by simp [formsOk, ok_clean hs hg self e]
  | e :: e' :: es, _, _ => by
    simp [formsOk, ok_clean hs hg self e, formsOk_clean hs hg self (e' :: es)]
end

/-- Procedure number `i` of `p` gives a value, writes to nothing and keeps to the rules. -/
def Good (p : Program) (i : Nat) (f : Proc) : Prop :=
  f.body.value [] = true ∧ f.body.writes [] = false ∧ f.body.ok p [] i f.params true = true

instance (p i f) : Decidable (Good p i f) := by unfold Good; infer_instance

/-- The names keep to the rules. -/
def goodNames (l : List (String × List String)) : Bool :=
  let procs := l.map (·.1)
  distinct procs && procs.all validName &&
    l.all fun f => f.2.all validName && distinct (procs ++ f.2)

theorem infos_clean (p : Program)
    (h : ∀ f ∈ p, f.body.value [] = true ∧ f.body.writes [] = false) :
    p.infos = List.replicate p.length ⟨true, false⟩ := by
  have : ∀ (l : Program) (g : List Info), Clean g →
      (∀ f ∈ l, f.body.value [] = true ∧ f.body.writes [] = false) →
      l.foldl (fun g f => g ++ [⟨f.body.value g, f.body.writes g⟩]) g =
        g ++ List.replicate l.length ⟨true, false⟩ := by
    intro l
    induction l with
    | nil => simp
    | cons f l ih =>
      intro g hg hl
      obtain ⟨h1, h2⟩ := hl f (by simp)
      rw [List.foldl_cons, value_clean hg, writes_clean hg, h1, h2, ih]
      · rw [List.append_assoc, List.length_cons, List.replicate_succ]; rfl
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hg i hi
        · simpa using hi
      · exact fun f hf => hl f (by simp [hf])
  simpa [Program.infos] using this p [] (by simp [Clean]) h

theorem valid_of (p : Program) (h0 : p ≠ []) (hn : goodNames (sig p) = true)
    (h : ∀ (i : Nat) (f : Proc), p[i]? = some f → Good p i f) : p.valid = true := by
  have hm : ∀ f ∈ p, f.body.value [] = true ∧ f.body.writes [] = false := fun f hf => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    exact ⟨(h i f hi).1, (h i f hi).2.1⟩
  have hc : Clean (List.replicate p.length ⟨true, false⟩) := fun i hi => List.eq_of_mem_replicate hi
  simp only [goodNames, sig, List.map_map, Bool.and_eq_true, List.all_eq_true, List.mem_map] at hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn
  simp only [Program.valid, infos_clean p hm, Bool.and_eq_true]
  refine ⟨⟨⟨h1, ?_⟩, ?_⟩, ?_⟩
  · simpa [List.all_eq_true] using h2
  · rw [List.all_eq_true]
    intro i hi
    have hi : i < p.length := by simpa using hi
    rw [List.getElem?_eq_getElem hi]
    obtain ⟨h4, h5⟩ := h3 _ ⟨p[i], List.getElem_mem hi, rfl⟩
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨h4, h5⟩, ?_⟩
    rw [ok_clean (q := p) rfl hc i]
    exact (h i _ (List.getElem?_eq_getElem hi)).2.2
  · obtain ⟨f, l, rfl⟩ : ∃ f l, p = f :: l := by
      cases p with
      | nil => exact absurd rfl h0
      | cons f l => exact ⟨f, l, rfl⟩
    rw [List.getLast?_cons, List.length_cons, List.getLast?_replicate]
    simp

/-- A fixed part `a`, checked together with stand-ins `b'` for the procedures `b` that follow it. -/
theorem valid_append (a b b' : Program) (hs : sig b = sig b') (h0 : b ≠ [])
    (hn : goodNames (sig (a ++ b')) = true)
    (ha : ∀ i : Fin a.length, Good (a ++ b') i a[i])
    (hb : ∀ (i : Nat) (f : Proc), b[i]? = some f → Good (a ++ b) (a.length + i) f) :
    (a ++ b).valid = true := by
  have hs : sig (a ++ b) = sig (a ++ b') := by
    simp only [sig, List.map_append] at hs ⊢; rw [hs]
  refine valid_of _ (by simp [h0]) (hs ▸ hn) fun i f hf => ?_
  by_cases hi : i < a.length
  · rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at hf
    cases hf
    obtain ⟨h1, h2, h3⟩ := ha ⟨i, hi⟩
    exact ⟨h1, h2, by rw [ok_clean hs (by simp [Clean]) i]; exact h3⟩
  · rw [List.getElem?_append_right (by omega)] at hf
    have := hb _ f hf
    rwa [show a.length + (i - a.length) = i by omega] at this

end BetterBound.Machines
