import BetterBound.Machines.Image
/-!
# The RAMs copy our programs

For each program of the language there is a program of the word RAM that does the same with at most a
constant number of instructions for each step, and a program of the RAM that pays for each digit. This
holds as long as the numbers of the program fit into the words of the machine.
-/
namespace BetterBound.Machines

/-- A number between `-M` and `M`, or no number at all. -/
def Under (M : Nat) : Val → Prop
  | .int z => z.natAbs < M
  | _ => True

/-- All numbers that come up when `p` runs with the input `args` lie between `-M` and `M`: those in the
input, those that stand in the program, and the results of operations. -/
def Program.Under (p : Program) (M : Nat) (args : List Data) : Prop :=
  let r := putAll args []
  (∀ v ∈ r.1, Machines.Under M v) ∧ (∀ cells ∈ r.2, ∀ v ∈ cells, Machines.Under M v) ∧
  ∃ g v H w, p[p.length - 1]? = some g ∧ Ev p (Machines.Under M) r.1 (.one g.body) r.2 [v] H w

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

/-- **The word RAM copies each program of the language with a constant number of instructions for each
step**, as long as the words are long enough for the input, the steps and the numbers. The answer is
then in cell 5. -/
theorem copies_us (p : Program) (hp : p.valid = true) : ∃ (R : List Instr) (lo C : Nat),
    ∀ (args : List Data) (M T w : Nat) (d : Data), p.Answers args (fun e t => e = d ∧ t = T) →
      Program.Under p M args → (input lo (M + 1) args).length + C * (T + M + 1) < 2 ^ w →
      ∃ t m, Stops w R (input lo (M + 1) args) t m ∧ t ≤ C * (T + 1) ∧ Reads (M + 1) m (m 5) d := by
  obtain ⟨C, hC, h⟩ := lowMain_ok hp
  obtain ⟨L, hL⟩ := tame_lowAll p p.length (p.length - 1) 5 (Nat.le_refl _)
  -- there is room for the arguments, whose number the last procedure tells
  let k := (p[p.length - 1]?.map (·.params.length)).getD 0
  let lo := L + k + 7
  let code (B w : Nat) (hB : B < 2 ^ w) : List Instr := (wordTarget lo B w hB (by omega)).flat (2 * lo) (lowMain p)
  have same : ∀ B w hB, code B w hB = code 0 0 (by decide) := fun B w hB => flat_same hB _ _ _ _
  refine ⟨loads lo ++ (code 0 0 (by decide) ++ [.const 6 5, .store 6 5]), lo, 2 * C + 2 * lo + 4,
    fun args M T w d ha hu hw => ?_⟩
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

/-- **The RAM that pays for each digit copies each program of the language**, and each step costs at
most a constant times as much as the longest number has digits. The answer is then in cell 5. -/
theorem copies_us (p : Program) (hp : p.valid = true) : ∃ (R : List Instr) (lo C : Nat),
    ∀ (args : List Data) (M T : Nat) (d : Data), p.Answers args (fun e t => e = d ∧ t = T) →
      Program.Under p M args → let x := input lo (M + 1) args
      ∃ t m, Stops R (x.map Int.ofNat) t m ∧ t ≤ C * (T + 1) * len (x.length + T + M : Nat) ∧
        Reads (M + 1) (fun a => (m a).toNat) (m 5).toNat d := by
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
  refine ⟨u, g'.mem, ⟨_, u2⟩, ?_, ?_⟩
  · have u1 : u ≤ 2 * (3 * len B) * t + 0 := u1
    have b1 : B ≤ (C + 8) * (x.length + T + M) := by
      have := Nat.mul_le_mul_left C (show T + 1 ≤ x.length + T + M by omega)
      rw [Nat.add_mul]; omega
    have b2 := Nat.le_trans (len_mono b1) (len_mul_le _ _)
    calc u ≤ 2 * (3 * len B) * t := u1
      _ ≤ 2 * (3 * ((len (C + 8 : Nat) + 1) * len (x.length + T + M : Nat))) * (C * (T + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b2)) r2
      _ = _ := by rw [show 6 = 2 * 3 from rfl]; ac_rfl
  · have h5 : g'.mem 5 = s'.reg 5 := g3 5 (by omega) (by omega)
    rw [h5]
    exact r3 _ fun a ha => by change (g'.mem a).toNat = _; rw [g4 a ha]; rfl

end LogRam
end BetterBound.Machines
