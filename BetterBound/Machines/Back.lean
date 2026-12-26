import BetterBound.Machines.Image
/-!
# The RAMs copy our programs

For each program of the language there is a program of the word RAM that finds the same answer with at
most a constant number of instructions for each step, as long as the numbers of the run fit into the
words of the machine. On the RAM that pays for each digit it costs at most a constant times `log` more.

A machine has only words, so numbers, `#t`, `#f` and vectors need a form there. A number `z` is stored
as `z + M + 1`, where `M` is larger than all numbers of the run, and `M + 1` itself is a part of the
input (`input` in `Image`). Every run that ends has such an `M` (`under_exists`). On the word RAM `M` can
be chosen from the word length alone, since a larger `M` changes nothing but how long the words must be.
The word for an answer has no sign of its own of what kind of value it is: `Reads` says that it is the
right one when it is read as the answer.
-/
namespace BetterBound.Machines

/-- A number between `-M` and `M`, or no number at all. -/
def Under (M : Nat) : Val → Prop
  | .int z => z.natAbs < M
  | _ => True

/-- All numbers that come up when `p` runs with the input `args` lie between `-M` and `M`: those in the
input, those in the program that are reached, and the results of operations. -/
def Program.Under (p : Program) (M : Nat) (args : List Data) : Prop :=
  let r := putAll args []
  (∀ v ∈ r.1, Machines.Under M v) ∧ (∀ cells ∈ r.2, ∀ v ∈ cells, Machines.Under M v) ∧
  ∃ g v H w, p[p.length - 1]? = some g ∧ Ev p (Machines.Under M) r.1 (.one g.body) r.2 [v] H w

theorem Under.mono {M N : Nat} (h : M ≤ N) (v : Val) (hv : Under M v) : Under N v := by
  cases v <;> simp only [Under] at *; omega
/-- A run needs only finitely many numbers. -/
theorem Ev.under {p : Program} {env c H vs H' w} (h : Ev p (fun _ => True) env c H vs H' w) :
    ∃ M, Ev p (Under M) env c H vs H' w := by
  have val (v : Val) : ∃ M, Under M v := by
    cases v with
    | int z => exact ⟨z.natAbs + 1, by simp [Under]⟩
    | _ => exact ⟨0, trivial⟩
  induction h with
  | @int env n H h => obtain ⟨M, h⟩ := val (.int n); exact ⟨M, .int h⟩
  | bool => exact ⟨0, .bool⟩
  | var h => exact ⟨0, .var h⟩
  | @op env o es vs v H H₁ H₂ n k _ h2 h3 ih =>
    obtain ⟨M, h⟩ := ih; obtain ⟨N, h'⟩ := val v
    exact ⟨max M N, .op (h.mono (Under.mono (Nat.le_max_left ..))) h2 (Under.mono (Nat.le_max_right ..) _ h')⟩
  | call _ h2 h3 _ ih1 ih2 =>
    obtain ⟨M, h⟩ := ih1; obtain ⟨N, h'⟩ := ih2
    exact ⟨max M N, .call (h.mono (Under.mono (Nat.le_max_left ..))) h2 h3 (h'.mono (Under.mono (Nat.le_max_right ..)))⟩
  | yes _ h2 _ ih1 ih2 =>
    obtain ⟨M, h⟩ := ih1; obtain ⟨N, h'⟩ := ih2
    exact ⟨max M N, .yes (h.mono (Under.mono (Nat.le_max_left ..))) h2 (h'.mono (Under.mono (Nat.le_max_right ..)))⟩
  | no _ _ ih1 ih2 =>
    obtain ⟨M, h⟩ := ih1; obtain ⟨N, h'⟩ := ih2
    exact ⟨max M N, .no (h.mono (Under.mono (Nat.le_max_left ..))) (h'.mono (Under.mono (Nat.le_max_right ..)))⟩
  | then_ _ h2 _ ih1 ih2 =>
    obtain ⟨M, h⟩ := ih1; obtain ⟨N, h'⟩ := ih2
    exact ⟨max M N, .then_ (h.mono (Under.mono (Nat.le_max_left ..))) h2 (h'.mono (Under.mono (Nat.le_max_right ..)))⟩
  | not_ _ ih => obtain ⟨M, h⟩ := ih; exact ⟨M, .not_ h⟩
  | bind _ _ ih1 ih2 =>
    obtain ⟨M, h⟩ := ih1; obtain ⟨N, h'⟩ := ih2
    exact ⟨max M N, .bind (h.mono (Under.mono (Nat.le_max_left ..))) (h'.mono (Under.mono (Nat.le_max_right ..)))⟩
  | last _ ih => obtain ⟨M, h⟩ := ih; exact ⟨M, .last h⟩
  | begin _ _ ih1 ih2 =>
    obtain ⟨M, h⟩ := ih1; obtain ⟨N, h'⟩ := ih2
    exact ⟨max M N, .begin (h.mono (Under.mono (Nat.le_max_left ..))) (h'.mono (Under.mono (Nat.le_max_right ..)))⟩
  | nil => exact ⟨0, .nil⟩
  | cons _ _ ih1 ih2 =>
    obtain ⟨M, h⟩ := ih1; obtain ⟨N, h'⟩ := ih2
    exact ⟨max M N, .cons (h.mono (Under.mono (Nat.le_max_left ..))) (h'.mono (Under.mono (Nat.le_max_right ..)))⟩

theorem under_all (l : List Val) : ∃ M, ∀ v ∈ l, Under M v := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons v l ih =>
    obtain ⟨M, h⟩ := ih
    obtain ⟨N, h'⟩ : ∃ M, Under M v := by
      cases v with
      | int z => exact ⟨z.natAbs + 1, by simp [Under]⟩
      | _ => exact ⟨0, trivial⟩
    refine ⟨max M N, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Under.mono (Nat.le_max_right ..) _ h'
    · exact Under.mono (Nat.le_max_left ..) _ (h u hu)

/-- **Every run that ends has such an `M`.** -/
theorem Program.under_exists {p : Program} (hp : p.valid = true) {args Q} (h : p.Answers args Q) :
    ∃ M, Program.Under p M args := by
  obtain ⟨g, hg, hl, n, v, t, h1, _⟩ := h
  obtain ⟨C, hC⟩ := exists_work hp (p.length - 1)
  obtain ⟨w, h3, h4⟩ := hC g hg _ _ _ _ _ h1
  obtain ⟨M1, e1⟩ := Ev.under (h3.mono fun _ _ => trivial)
  obtain ⟨M2, e2⟩ := under_all (putAll args []).1
  obtain ⟨M3, e3⟩ := under_all (putAll args []).2.flatten
  refine ⟨max M1 (max M2 M3), fun v hv => Under.mono (by omega) _ (e2 v hv),
    fun c hc v hv => Under.mono (by omega) _ (e3 v (List.mem_flatten.mpr ⟨c, hc, hv⟩)),
    g, v, _, w, hg, e1.mono (Under.mono (by omega))⟩

theorem Under.fits {M : Nat} {v : Val} (h : Under M v) : Fits (M + 1) v := by
  cases v <;> simp only [Under, Fits] at h ⊢; omega

theorem word_le {K a : Nat} {H : Heap} {v : Val} (hf : Fits K v) {e : Nat} (hK : 1 ≤ K)
    (he : ∀ (id b : Nat), (addresses a H)[id]? = some b → b ≤ e) : word K (addresses a H) v ≤ e + 2 * K := by
  cases v with
  | int z => simp only [Fits] at hf; simp only [word]; omega
  | bool b => cases b <;> simp [word]; omega
  | vec id =>
    simp only [word, List.getD_eq_getElem?_getD]
    cases h : (addresses a H)[id]? with
    | none => simp
    | some b => have := he id b h; simp; omega

theorem blocks_le {K e : Nat} {A : List Nat} : ∀ (H : Heap), (blocks K A H).length ≤ e →
    (∀ cells ∈ H, ∀ v ∈ cells, word K A v ≤ e + 2 * K) → ∀ x ∈ blocks K A H, x ≤ e + 2 * K
  | [], _, _ => by simp [blocks]
  | c :: H, hl, hw => by
    have hlen : (blocks K A (c :: H)).length = c.length + 1 + (blocks K A H).length := by simp [blocks]; omega
    intro x hx
    simp only [blocks, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hx
    rcases hx with rfl | ⟨v, hv, rfl⟩ | hx
    · omega
    · exact hw c List.mem_cons_self v hv
    · exact blocks_le H (by omega) (fun cs hc => hw cs (List.mem_cons_of_mem _ hc)) x hx

theorem image_le {lo K : Nat} {vs : List Val} {H : Heap} (hlo : 5 + vs.length ≤ lo) (hK : 1 ≤ K)
    (hv : ∀ v ∈ vs, Fits K v) (hf : ∀ cells ∈ H, ∀ v ∈ cells, Fits K v)
    (hk : ∀ cells ∈ H, ∀ v ∈ cells, Known H.length v) :
    ∀ i, (image lo K vs H).getD i 0 ≤ (image lo K vs H).length + 2 * K := by
  have hr := image_rep hlo hk hf
  have hl := image_length (K := K) (H := H) hlo
  have he : ∀ (id b : Nat), (addresses lo H)[id]? = some b → b ≤ (image lo K vs H).length := fun id b h => by
    have h1 := (List.getElem?_eq_some_iff.mp h).1
    rw [length_addresses] at h1
    have := (hr.block h (List.getElem?_eq_getElem h1)).2.1; omega
  have hw : ∀ {v}, Fits K v → word K (addresses lo H) v ≤ (image lo K vs H).length + 2 * K := fun h =>
    word_le h hK he
  have hb := blocks_le (K := K) (A := addresses lo H) (e := (image lo K vs H).length) H (by omega)
    fun cs hc v hv => hw (hf cs hc v hv)
  have main : ∀ x ∈ image lo K vs H, x ≤ (image lo K vs H).length + 2 * K := by
    intro x hx
    have h3 : lo + (blocks K (addresses lo H) H).length + 2 * K ≤ (image lo K vs H).length + 2 * K := by omega
    generalize (image lo K vs H).length + 2 * K = E at *
    simp only [image, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_replicate] at hx
    rcases hx with ((hx | ⟨v, h1, rfl⟩) | ⟨-, rfl⟩) | hx
    · omega
    · exact hw (hv v h1)
    · omega
    · exact hb x hx
  intro i
  rw [List.getD_eq_getElem?_getD]
  cases h : (image lo K vs H)[i]? with
  | none => simp
  | some x => exact main x (List.mem_of_getElem? h)

/-- The commands for the whole program, with the input from register 5 on. -/
def lowMain (p : Program) : Cmd := lowAll p p.length (p.length - 1) 5

/-- **The commands give the answer**, in register 5. -/
theorem lowMain_ok {p : Program} (hp : p.valid = true) : ∃ C, 1 ≤ C ∧ ∀ (args : List Data) (M T : Nat) (d : Data),
    p.Answers args (fun e t => e = d ∧ t = T) → Program.Under p M args → ∀ lo B s x, 5 + args.length ≤ lo →
    x = input lo (M + 1) args → x.length + C * (T + 1) + 4 * (M + 1) ≤ B →
    (∀ i, i < lo → i ≠ 2 → s.reg i = x.getD i 0) → (∀ i, lo ≤ i → s.mem i = x.getD i 0) → Small B s →
    Run lo B (lowMain p) s (C * (T + 1)) fun s' => ∀ m : Nat → Nat, (∀ a, lo ≤ a → m a = s'.mem a) →
      Reads (M + 1) m (s'.reg 5) d := by
  obtain ⟨C, hC⟩ := exists_work hp (p.length - 1)
  refine ⟨20 * C + 5, by omega, fun args M T d ha hu lo B s x hlo hx hB hreg hmem hs => ?_⟩
  obtain ⟨g, hg, hl, n, v, t, h1, d', h2, rfl, rfl⟩ := ha
  obtain ⟨hu1, hu2, g', v', H', w', hg', hu3⟩ := hu
  cases hg.symm.trans hg'
  obtain ⟨w, h3, h4⟩ := hC g hg _ _ _ _ _ h1
  obtain ⟨e1, e2, e3⟩ := (hu3.mono fun _ _ => trivial).unique h3
  cases e1; subst e2; subst e3
  obtain ⟨hk1, hk2⟩ := putAll_known args [] (by simp)
  have hlen : (putAll args []).1.length = args.length := (putAll_spec args []).2.length
  simp only [Nat.sub_zero] at h4
  simp only [input] at hx
  generalize putAll args [] = r at *
  obtain ⟨vs, H⟩ := r
  dsimp only at *
  obtain ⟨i1, i2, i3, i4, i5⟩ := image_first (K := M + 1) (H := H) (vs := vs) (lo := lo) (by omega)
  rw [← hx] at i1 i2 i3 i4 i5
  have hrep := image_rep (K := M + 1) (vs := vs) (lo := lo) (by omega) hk2 fun c hc v hv => (hu2 c hc v hv).fits
  rw [← hx] at hrep
  have r3 : s.reg 3 = x.length := (hreg 3 (by omega) (by omega)).trans i3
  have h5 : (20 * C + 5) * (t.steps + 1) = 20 * (C * (t.steps + 1)) + 5 * (t.steps + 1) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hlt : p.length - 1 < p.length := by
    have := (List.getElem?_eq_some_iff.mp hg).1; omega
  obtain ⟨t', s', k1, k2, A', k3, k4, k5, k6, k7⟩ := lowAll_ok (lo := lo) (B := B) (K := M + 1) (by omega)
    (tail_of_valid hp) p.length (p.length - 1) hlt g hg 5
    (addresses lo H) H s vs v t.heap w'
    ⟨(hreg 0 (by omega) (by omega)).trans i1, (hreg 1 (by omega) (by omega)).trans i2,
      (hreg 4 (by omega) (by omega)).trans i4, by omega⟩ hs
    (by rw [r3]; exact hrep.congr hmem) hl (fun i v hv => by
      have hi := (List.getElem?_eq_some_iff.mp hv).1
      rw [hreg _ (by omega) (by omega), i5 i v hv]
      exact enc_word (hu1 v (List.mem_of_getElem? hv)).fits (by
        rw [length_addresses]; exact hk1 v (List.mem_of_getElem? hv)))
    (by omega) (hu3.mono fun _ h => h.fits)
  exact ⟨t', s', k1, by omega, fun m hm => reads_of_shows (k4.congr hm) _ h2 k5⟩

theorem Program.Answers.arity {p : Program} {args : List Data} {Q} (h : p.Answers args Q) :
    args.length = (p[p.length - 1]?.map (·.params.length)).getD 0 := by
  obtain ⟨g, h1, h2, _⟩ := h
  rw [h1, ← (putAll_spec args []).2.length, h2]; rfl

theorem input_le {p : Program} {M lo : Nat} {args : List Data} (hu : Program.Under p M args)
    (hlo : 5 + args.length ≤ lo) (i : Nat) :
    (input lo (M + 1) args).getD i 0 ≤ (input lo (M + 1) args).length + 2 * (M + 1) :=
  image_le (by rw [(putAll_spec args []).2.length]; exact hlo) (by omega) (fun v hv => (hu.1 v hv).fits)
    (fun c hc v hv => (hu.2.1 c hc v hv).fits) (putAll_known args [] (by simp)).2 i

theorem input_first {lo K : Nat} {args : List Data} (hlo : 5 + args.length ≤ lo) :
    (input lo K args).getD 0 0 = 0 ∧ (input lo K args).getD 1 0 = 1 :=
  have h := image_first (K := K) (H := (putAll args []).2) (vs := (putAll args []).1) (lo := lo)
    (by rw [(putAll_spec args []).2.length]; exact hlo)
  ⟨h.1, h.2.1⟩

/-- The instructions do not depend on how large the numbers may be. -/
theorem flat_same {lo B w : Nat} (hB : B < 2 ^ w) (h h' : 1 < lo) (c : Cmd) : ∀ l,
    (wordTarget lo B w hB h).flat l c = (wordTarget lo 0 0 (by omega) h').flat l c := by
  induction c with
  | seq a b iha ihb => intro l; simp only [Target.flat, iha, ihb]; rfl
  | ifLess i j a b iha ihb => intro l; simp only [Target.flat, iha, ihb]; rfl
  | «while» i j a iha => intro l; simp only [Target.flat, iha]; rfl
  | _ => intro l; rfl

theorem flat_same_log {lo B : Nat} (h h' : 2 < lo) (c : Cmd) : ∀ l,
    (logTarget lo B h).flat l c = (logTarget lo 0 h').flat l c := by
  induction c with
  | seq a b iha ihb => intro l; simp only [Target.flat, iha, ihb]; rfl
  | ifLess i j a b iha ihb => intro l; simp only [Target.flat, iha, ihb]; rfl
  | «while» i j a iha => intro l; simp only [Target.flat, iha]; rfl
  | _ => intro l; rfl

/-! ## The word RAM -/

namespace WordRam

/-- Copy the first cells of the memory to the registers. -/
def loads : Nat → List Instr
  | 0 => []
  | n + 1 => loads n ++ [.const n n, .load n n]

theorem length_loads (n : Nat) : (loads n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [loads, ih]; omega

theorem loads_ok {w : Nat} {R : List Instr} {x : List Nat} : ∀ n, n ≤ 2 ^ w → Stands R 0 (loads n) →
    Gets (step w R) (start x) (2 * n) ⟨2 * n, fun i => if i < n then x.getD i 0 else 0, fun i => x.getD i 0⟩
  | 0, _, _ => by simpa [start] using Gets.refl
  | n + 1, hn, h => by
    simp only [loads, stands_append, length_loads, Nat.zero_add] at h
    have ih := loads_ok (w := w) (x := x) n (by omega) h.1
    have h1 : R[2 * n]? = some (.const n n) := by simpa using h.2 0 (by simp)
    have h2 : R[2 * n + 1]? = some (.load n n) := by simpa using h.2 1 (by simp)
    have h := ((ih.trans (.one (k := 1) (t := 1) (by simp only [step, h1]; rfl) (Nat.le_refl _))).trans
      (.one (k := 1) (t := 1) (by simp only [step, h2]; rfl) (Nat.le_refl _))).le (t' := 2 * (n + 1)) (by omega)
    refine cast ?_ h
    congr 1
    simp only [Config.mk.injEq, and_true]
    refine ⟨by omega, ?_⟩
    funext i
    simp only [write_apply, ite_true, Nat.mod_eq_of_lt (show n < 2 ^ w by omega)]
    split
    · next h => subst h; simp
    · next h' => by_cases h : i < n
                 · rw [ite_eq_left h, ite_eq_left (by omega)]
                 · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- There is no multiplication in the commands. -/
theorem flat_plain {lo B w : Nat} (hB : B < 2 ^ w) (h : 1 < lo) (c : Cmd) : ∀ l, ∀ i ∈
    ((wordTarget lo B w hB h).flat l c : List Instr), i.multiplies = false := by
  induction c with
  | skip => intro l i hi; cases hi
  | seq a b iha ihb =>
    intro l i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact iha _ i hi
    · exact ihb _ i hi
  | ifLess j k a b iha ihb =>
    intro l i hi
    rcases List.mem_append.mp hi with hi | hi
    · cases List.mem_singleton.mp hi; rfl
    rcases List.mem_append.mp hi with hi | hi
    · exact ihb _ i hi
    rcases List.mem_append.mp hi with hi | hi
    · cases List.mem_singleton.mp hi; rfl
    · exact iha _ i hi
  | «while» j k a iha =>
    intro l i hi
    rcases List.mem_append.mp hi with hi | hi
    · cases List.mem_singleton.mp hi; rfl
    rcases List.mem_append.mp hi with hi | hi
    · cases List.mem_singleton.mp hi; rfl
    rcases List.mem_append.mp hi with hi | hi
    · exact iha _ i hi
    · cases List.mem_singleton.mp hi; rfl
  | _ => intro l i hi; cases List.mem_singleton.mp hi; rfl

theorem loads_plain (n : Nat) : ∀ i ∈ loads n, i.multiplies = false := by
  induction n with
  | zero => intro i hi; cases hi
  | succ n ih =>
    intro i hi
    simp only [loads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | rfl | rfl
    · exact ih i hi
    · rfl
    · rfl

/-- **The word RAM copies each program of the language with a constant number of instructions for each
step.** For each program `p` there are a program `R` of the word RAM, without multiplication, and a
number `C`, both depending only on `p`, with this property. Let `p` answer the input `args` with `d`
after `T` steps, and let all numbers of the run lie between `-M` and `M`. If the words have room for the
size of the input plus `C * (T + M + 1)`, then all of the input consists of such words, and `R` stops
after at most `C * (T + 1)` instructions with the answer `d` in cell 5. -/
theorem copies_us (p : Program) (hp : p.valid = true) : ∃ (R : List Instr) (lo C : Nat),
    (∀ i ∈ R, i.multiplies = false) ∧ ∀ (args : List Data) (M T w : Nat) (d : Data), p.Answers args (fun e t => e = d ∧ t = T) →
      Program.Under p M args → (input lo (M + 1) args).length + C * (T + M + 1) < 2 ^ w →
      (∀ a ∈ input lo (M + 1) args, a < 2 ^ w) ∧
      ∃ t m, Stops w R (input lo (M + 1) args) t m ∧ t ≤ C * (T + 1) ∧ Reads (M + 1) m (m 5) d := by
  obtain ⟨C, hC, h⟩ := lowMain_ok hp
  obtain ⟨L, hL⟩ := tame_lowAll p p.length (p.length - 1) 5 (Nat.le_refl _)
  -- there is room for the arguments, whose number the last procedure tells
  let k := (p[p.length - 1]?.map (·.params.length)).getD 0
  let lo := L + k + 7
  let code (B w : Nat) (hB : B < 2 ^ w) : List Instr := (wordTarget lo B w hB (by omega)).flat (2 * lo) (lowMain p)
  have same : ∀ B w hB, code B w hB = code 0 0 (by decide) := fun B w hB => flat_same hB _ _ _ _
  refine ⟨loads lo ++ (code 0 0 (by decide) ++ [.const 6 5, .store 6 5]), lo, 2 * C + 2 * lo + 4,
    fun i hi => ?_, fun args M T w d ha hu hw => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi | rfl | rfl
    · exact loads_plain _ i hi
    · exact flat_plain _ _ _ _ i hi
    · rfl
    · rfl
  have hk : args.length = k := Program.Answers.arity ha
  have hlen : lo ≤ (input lo (M + 1) args).length := by
    have hl : (putAll args []).1.length = args.length := (putAll_spec args []).2.length
    rw [input, image_length (by omega)]; omega
  have hsmall : ∀ i, (input lo (M + 1) args).getD i 0 ≤ (input lo (M + 1) args).length + 2 * (M + 1) :=
    input_le hu (by omega)
  have hfirst := input_first (lo := lo) (K := M + 1) (args := args) (by omega)
  have e1 : (2 * C + 2 * lo + 4) * (T + M + 1) =
      C * (T + 1) + C * M + C * (T + M + 1) + 2 * lo * (T + M + 1) + 4 * (T + M + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul]; omega
  have e2 : (2 * C + 2 * lo + 4) * (T + 1) = 2 * (C * (T + 1)) + (2 * (lo * T) + 2 * lo) + 4 * (T + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul]; omega
  generalize hx : input lo (M + 1) args = x at *
  let B := x.length + C * (T + 1) + 4 * (M + 1)
  have hB : B < 2 ^ w := by omega
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    have := hsmall i
    rw [List.getD_eq_getElem?_getD, hi] at this
    simp only [Option.getD_some] at this; omega
  let s : Store := ⟨fun i => if i < lo then x.getD i 0 else 0, fun i => x.getD i 0⟩
  have hs : Small B s := by
    refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩
    · simp only [s]; rw [ite_eq_left (by omega)]; exact hfirst.1
    · simp only [s]; rw [ite_eq_left (by omega)]; exact hfirst.2
    · have := hsmall i; simp only [s]; split <;> omega
    · have := hsmall i; simp only [s]; omega
  obtain ⟨t, s', r1, r2, r3⟩ := h args M T d ha hu lo B s x (by omega) hx.symm (Nat.le_refl _)
    (fun i hi _ => by simp only [s]; rw [ite_eq_left hi]) (fun _ _ => rfl) hs
  generalize hR : loads lo ++ (code 0 0 (by decide) ++ [.const 6 5, .store 6 5]) = R at *
  have hst : Stands R 0 (loads lo ++ (code 0 0 (by decide) ++ [.const 6 5, .store 6 5])) := by
    intro i _; rw [hR, Nat.zero_add]
  rw [stands_append, stands_append, length_loads, Nat.zero_add] at hst
  obtain ⟨g', g1, g2⟩ := (wordTarget lo B w hB (by omega)).flat_ok r1 (hL lo (by omega)) hs
    (by have := hst.2.1; rw [← same B w hB] at this; exact this) rfl
  have hl2 : ((wordTarget lo B w hB (by omega)).flat (2 * lo) (lowMain p)).length = (code 0 0 (by decide)).length :=
    congrArg _ (same B w hB)
  rw [hl2] at g2
  have g2 : g' = ⟨_, s'.reg, s'.mem⟩ := g2
  subst g2
  generalize hc : (code 0 0 (by decide)).length = c at *
  have h1 : R[2 * lo + c]? = some (.const 6 5) := by simpa using hst.2.2 0 (by simp)
  have h2 : R[2 * lo + c + 1]? = some (.store 6 5) := by simpa using hst.2.2 1 (by simp)
  have h3 : R[2 * lo + c + 1 + 1]? = none := by
    rw [List.getElem?_eq_none]; rw [← hR]; simp [length_loads, hc]; omega
  have h6 : 5 % 2 ^ w = 5 := Nat.mod_eq_of_lt (by omega)
  have f0 := loads_ok (w := w) (R := R) (x := x) lo (by omega) hst.1
  have f1 : Gets (step w R) ⟨2 * lo + c, s'.reg, s'.mem⟩ 1 ⟨2 * lo + c + 1, write s'.reg 6 5, s'.mem⟩ :=
    .one (k := 1) (by simp only [step, h1, h6]) (Nat.le_refl _)
  have f2 : Gets (step w R) ⟨2 * lo + c + 1, write s'.reg 6 5, s'.mem⟩ 1
      ⟨2 * lo + c + 1 + 1, write s'.reg 6 5, write s'.mem 5 (s'.reg 5)⟩ :=
    .one (k := 1) (by simp only [step, h2, write_apply]; rfl) (Nat.le_refl _)
  obtain ⟨u, u1, u2⟩ := (((f0.trans g1).trans f1).trans f2) 0 _ (.stop (by simp only [step, h3]))
  refine ⟨u, _, ⟨_, _, u2⟩, ?_, ?_⟩
  · change u ≤ 2 * lo + 2 * 1 * t + 1 + 1 + 0 at u1
    omega
  · rw [write_same]; exact r3 _ fun a ha => write_other _ _ (by omega)

end WordRam

/-! ## The RAM that pays for each digit -/

namespace LogRam

theorem len_mul_le (a b : Nat) : len (a * b : Nat) ≤ (len a + 1) * len b := by
  have h := log2_mul_le a b
  have h1 : 1 ≤ len b := len_pos _
  have h2 : len (a * b : Nat) ≤ len a + len b := by
    simp only [len, Int.natAbs_natCast]; omega
  have h3 := Nat.mul_le_mul_left (len a) h1
  rw [Nat.add_mul]; omega

/-- **The RAM that pays for each digit copies each program of the language**, and a step costs at most
a constant times as much as the size of the input, the number of steps and the largest number together
have digits. For each program `p` there are a program `R` of the machine and a number `C`, both depending
only on `p`, with this property. Let `p` answer the input `args` with `d` after `T` steps, and let all
numbers of the run lie between `-M` and `M`. Then `R` comes to its end at the cost of at most
`C * (T + 1) * log (n + T + M)`, where `n` is the size of the input as words, and the answer `d` is in
cell 5. Below `lo` there are cells for the work of the machine, which mean nothing at the end. -/
theorem copies_us (p : Program) (hp : p.valid = true) : ∃ (R : List Instr) (lo C : Nat),
    ∀ (args : List Data) (M T : Nat) (d : Data), p.Answers args (fun e t => e = d ∧ t = T) →
      Program.Under p M args → let x := input lo (M + 1) args
      ∃ (t : Nat) (m : Nat → Int) (m' : Nat → Nat),
        Halts (step R) (start (x.map Int.ofNat)) t ⟨R.length, m⟩ ∧
        t ≤ C * (T + 1) * len (x.length + T + M : Nat) ∧
        (∀ a, a = 5 ∨ lo ≤ a → m a = m' a) ∧ Reads (M + 1) m' (m' 5) d := by
  obtain ⟨C, hC, h⟩ := lowMain_ok hp
  obtain ⟨L, hL⟩ := tame_lowAll p p.length (p.length - 1) 5 (Nat.le_refl _)
  let k := (p[p.length - 1]?.map (·.params.length)).getD 0
  let lo := L + k + 7
  let code (B : Nat) : List Instr := (logTarget lo B (by omega)).flat 0 (lowMain p)
  have same : ∀ B, code B = code 0 := fun B => flat_same_log _ _ _ _
  refine ⟨code 0, lo, 6 * C * (len (C + 8 : Nat) + 1), fun args M T d ha hu => ?_⟩
  have hk : args.length = k := Program.Answers.arity ha
  have hlen : lo ≤ (input lo (M + 1) args).length := by
    have hl : (putAll args []).1.length = args.length := (putAll_spec args []).2.length
    rw [input, image_length (by omega)]; omega
  have hsmall : ∀ i, (input lo (M + 1) args).getD i 0 ≤ (input lo (M + 1) args).length + 2 * (M + 1) :=
    input_le hu (by omega)
  have hfirst := input_first (lo := lo) (K := M + 1) (args := args) (by omega)
  generalize hx : input lo (M + 1) args = x at *
  let B := x.length + C * (T + 1) + 4 * (M + 1)
  let s : Store := ⟨fun i => x.getD i 0, fun i => x.getD i 0⟩
  have hs : Small B s := by
    refine ⟨hfirst.1, hfirst.2, fun i => ?_, fun i => ?_⟩ <;>
      (have := hsmall i; simp only [s]; omega)
  obtain ⟨t, s', r1, r2, r3⟩ := h args M T d ha hu lo B s x (by omega) hx.symm (Nat.le_refl _)
    (fun _ _ _ => rfl) (fun _ _ => rfl) hs
  have hget : ∀ i, (x.map Int.ofNat).getD i 0 = ((x.getD i 0 : Nat) : Int) := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases x[i]? <;> rfl
  have hst : Stands (code 0) 0 (code B) := by intro i _; rw [Nat.zero_add, same B]
  obtain ⟨g', g1, g2, g3, g4⟩ := (logTarget lo B (by omega)).flat_ok (g := start (x.map Int.ofNat)) r1
    (hL lo (by omega)) hs hst ⟨rfl, fun i _ _ => hget i, fun i _ => hget i⟩
  have hstop : step (code 0) g' = none := by
    have : (code 0)[g'.line]? = none := by
      rw [List.getElem?_eq_none]; rw [g2, ← same B, Nat.zero_add]; exact Nat.le_refl _
    simp only [step, this]
  obtain ⟨u, u1, u2⟩ := g1 0 _ (.stop hstop)
  have hline : g' = ⟨(code 0).length, g'.mem⟩ := by
    have : g'.line = (code 0).length := by rw [g2, ← same B, Nat.zero_add]; rfl
    rw [← this]; rfl
  refine ⟨u, g'.mem, fun a => if a = 5 then s'.reg 5 else s'.mem a, by rw [← hline]; exact u2, ?_,
    fun a ha => ?_, ?_⟩
  · have u1 : u ≤ 2 * (3 * len B) * t + 0 := u1
    have b1 : B ≤ (C + 8) * (x.length + T + M) := by
      have := Nat.mul_le_mul_left C (show T + 1 ≤ x.length + T + M by omega)
      rw [Nat.add_mul]; omega
    have b2 := Nat.le_trans (len_mono b1) (len_mul_le _ _)
    calc u ≤ 2 * (3 * len B) * t := u1
      _ ≤ 2 * (3 * ((len (C + 8 : Nat) + 1) * len (x.length + T + M : Nat))) * (C * (T + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b2)) r2
      _ = _ := by rw [show 6 = 2 * 3 from rfl]; ac_rfl
  · dsimp only
    split
    · next h => subst h; exact g3 5 (by omega) (by omega)
    · next h => exact g4 a (by omega)
  · exact r3 _ fun a ha => ite_eq_right (by omega)

end LogRam
end BetterBound.Machines
