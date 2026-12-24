import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Problems.EditDistance.Task

set_option linter.unusedSimpArgs false

/-!
# The reference program for `edit-distance`

The plain dynamic-programming table, kept one row at a time. This file uses only
Lean's core library.

Write `D i j` for the distance from the strand `s` without its first `i`
letters to `t` without its first `j` letters, so the answer is `D 0 0`. The last
row is `D m j = k - j` and the last column is `D i k = m - i`, where `m` and
`k` are the strands' lengths; every other entry is the least of
`D (i+1) j + 1`, `D i (j+1) + 1` and `D (i+1) (j+1)` plus 0 or 1, as the letters
`s[i]` and `t[j]` agree or not (`distance` in `Task.lean`).

The program first counts `m`, the leading 1s of its input, and from it finds
where the two strands start. It counts `k` by walking over `t`'s letters two
cells at a time. Then it goes through the rows from the last to the first, and
through each row from the last column to the first. Neighbouring entries of a
row differ by −1, 0 or +1 (`D_le_succ`, `D_succ_le`), so a row is
stored as these steps, two bits a column, in a vector `dv` the size of the
input: for column `j` the cells at the place of `t`'s letter `j`, the first
cell set when `D i j = D i (j+1)`, the second when `D i j + 1 = D i (j+1)`, and
neither when `D i j = D i (j+1) + 1`. So a vector of 0s is the last row. A row
is overwritten in place, from the last column down: the cells of column `j`
still hold the row below when column `j` of the new row is worked out.

While it sweeps a row, the program keeps the three entries it needs as numbers:
`diag` = `D (i+1) (j+1)` and `left` = `D i (j+1)`, and `up` = `D (i+1) j`,
rebuilt from `diag` and the stored step. It finds the least of `up + 1`,
`left + 1` and `diag + cost` by counting `r` up from 0 until it meets one of
them, so each entry costs about as many steps as its value. Its work grows like
`m · k · (m + k)`.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `row`, the input; 1 `n`, its length; 2 `m`; 3 `ts`, where
`t`'s letters start, `3m + 1`; 4 `ss`, where `s`'s letters start, `m + 1`; 5
`dv`, the vector of steps; 6 `sp`, just after the letter of `s` of the current
row; 7 `tp`, at the letter of `t` of the current column; 8 `q`, the cell after
`sp` or `tp`; 9 `sa` and 10 `sb`, the two bits of the current letter of `s`; 11
`base`, `D i k` of the row below; 12 `diag`; 13 `left`; 14 `up`; 15 `c1`, 16
`c2` and 17 `c3`, the three candidates; 18 `r`, their least; 19 `bit`, a bit
read; 20 `zero`; 21 `one`; 22 `p`, a counter for `k`. The answer is `left`.
-/

namespace BetterBound.Problems.EditDistance

open BetterBound BetterBound.Lang BetterBound.Scheme

/-! ## General facts about `distance` -/

/-- `distance` to an empty strand. -/
theorem distance_nil_right : ∀ s : List Nat, distance s [] = s.length
  | [] => rfl
  | _ :: _ => rfl

/-- Taking out the first letter of `s` costs at most one change. -/
theorem distance_cons_le (a : Nat) (s t : List Nat) : distance (a :: s) t ≤ distance s t + 1 := by
  cases t with
  | nil => rw [distance_cons_nil, distance_nil_right]; omega
  | cons b t => rw [distance_cons_cons]; omega

/-- Putting in a first letter of `t` costs at most one change. -/
theorem distance_le_cons (s : List Nat) (b : Nat) (t : List Nat) :
    distance s (b :: t) ≤ distance s t + 1 := by
  cases s with
  | nil => simp [distance_nil]
  | cons a s => rw [distance_cons_cons]; omega

/-- Taking out the first letter of `t` costs at most one change. -/
theorem distance_cons_le' : ∀ (s : List Nat) (b : Nat) (t : List Nat),
    distance s t ≤ distance s (b :: t) + 1
  | [], b, t => by simp [distance_nil]; omega
  | a :: s, b, t => by
    have h1 := distance_cons_le a s t
    have h2 := distance_cons_le' s b t
    rw [distance_cons_cons]; omega

/-- No two strands are further apart than their lengths together. -/
theorem distance_le_length : ∀ s t : List Nat, distance s t ≤ s.length + t.length
  | [], t => by simp [distance_nil]
  | a :: s, t => by
    have := distance_cons_le a s t
    have := distance_le_length s t
    simp; omega

/-- The distance between what is left of the strands after `i` and `j` letters. -/
def D (s t : List Nat) (i j : Nat) : Nat := distance (s.drop i) (t.drop j)

/-- The table's rule, for an entry that is not in the last row or column. -/
theorem D_step {s t : List Nat} {i j : Nat} (hi : i < s.length) (hj : j < t.length) :
    D s t i j = min (min (D s t (i + 1) j + 1) (D s t i (j + 1) + 1))
      (D s t (i + 1) (j + 1) + if s[i] = t[j] then 0 else 1) := by
  unfold D
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, distance_cons_cons]

/-- The last row: from nothing to the rest of `t`. -/
theorem D_last_row (s t : List Nat) (j : Nat) : D s t s.length j = t.length - j := by
  simp [D, distance_nil]

/-- The last column: from the rest of `s` to nothing. -/
theorem D_last_col (s t : List Nat) (i : Nat) : D s t i t.length = s.length - i := by
  simp [D, distance_nil_right]

/-- Neighbours in a row differ by at most one. -/
theorem D_le_succ (s t : List Nat) (i j : Nat) (hj : j < t.length) :
    D s t i j ≤ D s t i (j + 1) + 1 := by
  unfold D; rw [List.drop_eq_getElem_cons hj]; exact distance_le_cons _ _ _

/-- Neighbours in a row differ by at most one, the other way round. -/
theorem D_succ_le (s t : List Nat) (i j : Nat) (hj : j < t.length) :
    D s t i (j + 1) ≤ D s t i j + 1 := by
  unfold D; rw [List.drop_eq_getElem_cons hj]; exact distance_cons_le' _ _ _

/-- Every entry is at most the two lengths together. -/
theorem D_le (s t : List Nat) (i j : Nat) : D s t i j ≤ s.length + t.length := by
  have := distance_le_length (s.drop i) (t.drop j)
  simp [D] at *; omega

/-! ## The input row -/

/-- A strand's row: two bits a letter, the lower first. -/
theorem row_cons (a : Nat) (s : List Nat) :
    row (a :: s) = decide (a % 2 = 1) :: decide (a / 2 % 2 = 1) :: row s := by
  simp [row, digits]

theorem length_row : ∀ s : List Nat, (row s).length = 2 * s.length
  | [] => rfl
  | a :: s => by rw [row_cons]; simp [length_row s]; omega

/-- The two bits of letter `i` of a strand. -/
theorem row_get : ∀ (s : List Nat) (i : Nat) (h : i < s.length),
    (row s)[2 * i]? = some (decide (s[i] % 2 = 1)) ∧
      (row s)[2 * i + 1]? = some (decide (s[i] / 2 % 2 = 1))
  | [], _, h => by simp at h
  | a :: s, 0, _ => by simp [row_cons]
  | a :: s, i + 1, h => by
    have := row_get s i (by simp at h; omega)
    rw [row_cons, show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    simpa using this

/-- Two letters below 4 are equal when both their bits are. -/
theorem letter_eq : ∀ a, a < 4 → ∀ b, b < 4 →
    (a = b ↔ (decide (a % 2 = 1) = decide (b % 2 = 1) ∧
      decide (a / 2 % 2 = 1) = decide (b / 2 % 2 = 1))) := by decide


/-- The input row of `s` and `t`. -/
def input (s t : List Nat) : List Bool := List.replicate s.length true ++ false :: (row s ++ row t)

theorem length_input (s t : List Nat) :
    (input s t).length = 3 * s.length + 1 + 2 * t.length := by
  simp [input, length_row]; omega

/-- The leading 1s. -/
theorem input_lt {s t : List Nat} {j : Nat} (h : j < s.length) : (input s t)[j]? = some true := by
  rw [input, List.getElem?_append_left (by simpa using h)]; simp [h]

/-- The 0 after them. -/
theorem input_m (s t : List Nat) : (input s t)[s.length]? = some false := by
  rw [input, List.getElem?_append_right (by simp)]; simp

theorem input_after (s t : List Nat) (p : Nat) :
    (input s t)[s.length + 1 + p]? = (row s ++ row t)[p]? := by
  rw [input, List.getElem?_append_right (by simp; omega)]
  simp [show s.length + 1 + p - s.length = p + 1 by omega]

/-- The bits of `s`'s letter `i`. -/
theorem input_s {s t : List Nat} {i : Nat} (h : i < s.length) :
    (input s t)[s.length + 1 + 2 * i]? = some (decide (s[i] % 2 = 1)) ∧
      (input s t)[s.length + 1 + 2 * i + 1]? = some (decide (s[i] / 2 % 2 = 1)) := by
  have hl := length_row s
  obtain ⟨h1, h2⟩ := row_get s i h
  rw [input_after, Nat.add_assoc, input_after, List.getElem?_append_left (by omega),
    List.getElem?_append_left (by omega)]
  exact ⟨h1, h2⟩

/-- The bits of `t`'s letter `j`, which start at `3m + 1`. -/
theorem input_t {s t : List Nat} {j : Nat} (h : j < t.length) :
    (input s t)[3 * s.length + 1 + 2 * j]? = some (decide (t[j] % 2 = 1)) ∧
      (input s t)[3 * s.length + 1 + 2 * j + 1]? = some (decide (t[j] / 2 % 2 = 1)) := by
  have hl := length_row s
  obtain ⟨h1, h2⟩ := row_get t j h
  rw [show 3 * s.length + 1 + 2 * j = s.length + 1 + (2 * s.length + 2 * j) by omega,
    input_after, Nat.add_assoc, input_after, List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega), show 2 * s.length + 2 * j - (row s).length = 2 * j by omega,
    show 2 * s.length + 2 * j + 1 - (row s).length = 2 * j + 1 by omega]
  exact ⟨h1, h2⟩

/-! ## Small facts about steps, cells and letters -/

/-- The three ways two neighbours `a` (column `j`) and `b` (column `j + 1`) can differ. -/
theorem step_cases {a b : Nat} (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) :
    (if decide (a = b) then a = b else if decide (a + 1 = b) then a + 1 = b else a = b + 1) := by
  by_cases e : a = b
  · simp [e]
  · by_cases e' : a + 1 = b
    · simp [e, e']
    · simp [e, e']; omega

/-- Writing column `J`'s two cells leaves the other columns' cells as they were. -/
theorem col_set {V : List Bool} {ts J j : Nat} {c0 c1 : Bool} (hl : ts + 2 * J + 1 < V.length) :
    ((V.set (ts + 2 * J) c0).set (ts + 2 * J + 1) c1)[ts + 2 * j]? =
      (if j = J then some c0 else V[ts + 2 * j]?) ∧
    ((V.set (ts + 2 * J) c0).set (ts + 2 * J + 1) c1)[ts + 2 * j + 1]? =
      (if j = J then some c1 else V[ts + 2 * j + 1]?) := by
  by_cases e : j = J
  · subst e
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; simp
    · rw [List.getElem?_set_self (by simp; omega)]; simp
  · simp only [e, ite_false]
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

/-- The cost of a letter, from its bits. -/
theorem cost_eq {a b : Nat} (ha : a < 4) (hb : b < 4) :
    (if decide (b % 2 = 1) = decide (a % 2 = 1) ∧ decide (b / 2 % 2 = 1) = decide (a / 2 % 2 = 1)
      then 0 else 1) = (if a = b then 0 else 1) := by
  have := letter_eq a ha b hb
  by_cases e : a = b
  · subst e; simp
  · have : ¬ (decide (b % 2 = 1) = decide (a % 2 = 1) ∧
        decide (b / 2 % 2 = 1) = decide (a / 2 % 2 = 1)) := by
      intro ⟨h1, h2⟩; exact e (this.mpr ⟨h1.symm, h2.symm⟩)
    simp only [this, e, ite_false]

/-! ## Running straight-line code as a function -/

/-- Running straight-line code (no `fix`, no `again`) as a function: `none` for
a fault or for code it does not run. `ev_sound` turns a run of it into a `Big`
derivation, so `simp` can work out what a stretch of code with `if`s does. The
same as in `Multiply/Reference.lean`. -/
def ev : Stmt → State → Option State
  | .skip, s => some s
  | .op o, s => if (exec o.instr s).status = .running then some (exec o.instr s) else none
  | .seq a b, s => match ev a s with
    | some u => ev b u
    | none => none
  | .ite (.eq x y) t e, s =>
    match s.regs x, s.regs y with
    | .num m, .num n => if m = n then ev t (tick s 1) else (ev e (tick s 1)).map (tick · 1)
    | _, _ => none
  | .ite (.ne x y) t e, s =>
    match s.regs x, s.regs y with
    | .num m, .num n => if m = n then ev e (tick s 1) else (ev t (tick s 1)).map (tick · 1)
    | _, _ => none
  | _, _ => none

theorem ev_sound : ∀ (c : Stmt) (s t : State), ev c s = some t → Big c s t
  | .skip, s, t, h => by simp [ev] at h; subst h; exact Big.skip _
  | .op o, s, t, h => by
    simp only [ev] at h
    split at h
    · cases h; exact Big.op _ _ (by assumption)
    · cases h
  | .seq a b, s, t, h => by
    simp only [ev] at h
    split at h
    · exact Big.seq (ev_sound a s _ (by assumption)) (ev_sound b _ t h)
    · cases h
  | .ite (.eq x y) c e, s, t, h => by
    simp only [ev] at h
    split at h
    · rename_i m n hx hy
      split at h
      · exact Big.ite_eq_true hx hy (by assumption) (ev_sound c _ t h)
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Big.ite_eq_false hx hy (by assumption) (ev_sound e _ r hr)
    · cases h
  | .ite (.ne x y) c e, s, t, h => by
    simp only [ev] at h
    split at h
    · rename_i m n hx hy
      split at h
      · exact Big.ite_ne_false hx hy (by assumption) (ev_sound e _ t h)
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Big.ite_ne_true hx hy (by assumption) (ev_sound c _ r hr)
    · cases h
  | .fix _, _, _, h => by simp [ev] at h
  | .again, _, _, h => by simp [ev] at h

/-! ## The program -/

/-- The reference program: the full table, one row at a time. -/
def reference : Scheme.Program := scheme! "
(define (edit-distance row)
  (define n (vector-length row))
  (define m 0)
  (define ts 1)
  (define ss 0)
  (define dv 0)
  (define sp 0)
  (define tp 0)
  (define q 0)
  (define sa 0)
  (define sb 0)
  (define base 0)
  (define diag 0)
  (define left 0)
  (define up 0)
  (define c1 0)
  (define c2 0)
  (define c3 0)
  (define r 0)
  (define bit 0)
  (define zero 0)
  (define one 1)
  (define p 0)
  ; m := the number of leading 1s; ts := 3m + 1, where t's letters start
  (define (count-s)
    (set! bit (vector-ref row m))
    (if (= bit one)
        (begin
          (set! m (+ m 1))
          (set! ts (+ ts 3))
          (count-s))))
  ; left := the number of t's letters, as p walks over them two cells at a time
  (define (count-t)
    (if (not (= p n))
        (begin
          (set! p (+ p 2))
          (set! left (+ left 1))
          (count-t))))
  ; r := the least of c1, c2 and c3, counting up from 0
  (define (find-min)
    (if (not (= r c1))
        (if (not (= r c2))
            (if (not (= r c3))
                (begin
                  (set! r (+ r 1))
                  (find-min))))))
  ; one row, from the last column down: the new entry from up, left and diag
  (define (columns)
    (if (not (= tp ts))
        (begin
          (set! tp (- tp 2))
          (set! q (+ tp 1))
          ; up from diag and the step stored for this column in the row below
          (set! up diag)
          (set! bit (vector-ref dv tp))
          (if (= bit zero)
              (begin
                (set! bit (vector-ref dv q))
                (if (= bit zero)
                    (set! up (+ up 1))
                    (set! up (- up 1)))))
          ; c3 := diag, plus 1 unless the letters agree
          (set! c3 diag)
          (set! bit (vector-ref row tp))
          (if (not (= bit sa))
              (set! c3 (+ c3 1))
              (begin
                (set! bit (vector-ref row q))
                (if (not (= bit sb))
                    (set! c3 (+ c3 1)))))
          (set! c1 (+ up 1))
          (set! c2 (+ left 1))
          (set! r 0)
          (find-min)
          ; store the step from left to the new entry r, in place
          (if (= r c2)
              (begin
                (vector-set! dv tp zero)
                (vector-set! dv q zero))
              (if (= r left)
                  (begin
                    (vector-set! dv tp one)
                    (vector-set! dv q zero))
                  (begin
                    (vector-set! dv tp zero)
                    (vector-set! dv q one))))
          (set! diag up)
          (set! left r)
          (columns))))
  ; the rows, from the last letter of s up to the first
  (define (rows)
    (if (not (= sp ss))
        (begin
          (set! sp (- sp 2))
          (set! q (+ sp 1))
          (set! sa (vector-ref row sp))
          (set! sb (vector-ref row q))
          (set! diag base)
          (set! base (+ base 1))
          (set! left base)
          (set! tp n)
          (columns)
          (rows))))
  (count-s)
  (set! ss (+ m 1))
  (set! sp ts)
  (set! p ts)
  (count-t)
  (set! dv (make-vector n 0))
  (rows)
  left)"

/-! ## What it translates to -/

/-- `count-s`: count the leading 1s; `ts` grows by 3 with each. -/
def countS : Stmt := .fix (.seq (.op (.read 19 0 2))
  (.ite (.eq 19 21) (.seq (.op (.inc 2)) (.seq (Stmt.rep 3 (.op (.inc 3))) .again)) .skip))

/-- `count-t`: `p` walks over `t`'s letters, `left` counts them. -/
def countT : Stmt := .fix (.ite (.ne 22 1)
  (.seq (Stmt.rep 2 (.op (.inc 22))) (.seq (.op (.inc 13)) .again)) .skip)

/-- `find-min`: count `r` up until it meets `c1`, `c2` or `c3`. -/
def findMin : Stmt := .fix (.ite (.ne 18 15) (.ite (.ne 18 16) (.ite (.ne 18 17)
  (.seq (.op (.inc 18)) .again) .skip) .skip) .skip)

/-- The `if` that rebuilds `up` from `diag` and the stored step. -/
def upIf : Stmt := .ite (.eq 19 20)
  (.seq (.op (.read 19 5 8)) (.ite (.eq 19 20) (.op (.inc 14)) (.op (.dec 14)))) .skip

/-- The `if` that adds 1 to `c3` when the letters differ. -/
def costIf : Stmt := .ite (.ne 19 9) (.op (.inc 17))
  (.seq (.op (.read 19 0 8)) (.ite (.ne 19 10) (.op (.inc 17)) .skip))

/-- The `if` that stores the step from `left` to the new entry `r`. -/
def writeIf : Stmt := .ite (.eq 18 16) (.seq (.op (.write 5 7 20)) (.op (.write 5 8 20)))
  (.ite (.eq 18 13) (.seq (.op (.write 5 7 21)) (.op (.write 5 8 20)))
    (.seq (.op (.write 5 7 20)) (.op (.write 5 8 21))))

/-- A column, up to `up`: move `tp` to the column and rebuild `up`. -/
def colA1 : List Stmt := [Stmt.rep 2 (.op (.dec 7)), .seq (.op (.copy 8 7)) (.op (.inc 8)),
  .op (.copy 14 12), .op (.read 19 5 7), upIf]

/-- A column: `c3` is `diag` plus the cost of the letters. -/
def colA2 : List Stmt := [.op (.copy 17 12), .op (.read 19 0 7), costIf]

/-- A column: the other two candidates, and `r` from 0. -/
def colA3 : List Stmt := [.seq (.op (.copy 15 14)) (.op (.inc 15)),
  .seq (.op (.copy 16 13)) (.op (.inc 16)), .op (.const 18 0)]

/-- A column, after `find-min`: store the step and move on. -/
def colB : List Stmt := [writeIf, .op (.copy 12 14), .op (.copy 13 18)]

/-- `columns`. -/
def columns : Stmt :=
  .fix (.ite (.ne 7 3) (Stmt.block (colA1 ++ colA2 ++ colA3 ++ findMin :: colB ++ [.again])) .skip)

/-- One round of `rows`, before `columns`. -/
def rowA : List Stmt := [Stmt.rep 2 (.op (.dec 6)), .seq (.op (.copy 8 6)) (.op (.inc 8)),
  .op (.read 9 0 6), .op (.read 10 0 8), .op (.copy 12 11), .op (.inc 11), .op (.copy 13 11),
  .op (.copy 7 1)]

/-- `rows`. -/
def rows : Stmt := .fix (.ite (.ne 6 4) (Stmt.block (rowA ++ [columns, .again])) .skip)

/-- The program's twenty-two definitions. -/
def defs : List Stmt := [.op (.len 1 0), .op (.const 2 0), .op (.const 3 1), .op (.const 4 0),
  .op (.const 5 0), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 0), .op (.const 11 0), .op (.const 12 0), .op (.const 13 0),
  .op (.const 14 0), .op (.const 15 0), .op (.const 16 0), .op (.const 17 0),
  .op (.const 18 0), .op (.const 19 0), .op (.const 20 0), .op (.const 21 1), .op (.const 22 0)]

/-- The forms of the body before `rows`. -/
def setup : List Stmt := [countS, .seq (.op (.copy 4 2)) (.op (.inc 4)), .op (.copy 6 3),
  .op (.copy 22 3), countT, .op (.mkvec 5 1)]

theorem reference_main :
    reference.main = .seq (Stmt.block (defs ++ setup ++ [rows])) (.op (.copy 0 13)) := by
  decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-! ## Whole numbers in the proofs

The machine's numbers are integers, and every number in this program is the
cast of a natural number. These rules keep casts outside, as `↑(a + b)`, as
`SortBytes/Swaps.lean` explains, and decide the equalities between neighbours
that the program's tests meet. -/

theorem pull_add_one (a : Nat) : (a : Int) + 1 = ((a + 1 : Nat) : Int) := by omega
theorem pull_sub_one (a : Nat) : ((a + 1 : Nat) : Int) - 1 = (a : Int) := by omega
theorem pull_add_two_sub_one (a : Nat) : ((a + 2 : Nat) : Int) - 1 = ((a + 1 : Nat) : Int) := by
  omega
theorem self_eq_add_two (a : Nat) : (a = a + 1 + 1) = False := by
  simp only [eq_iff_iff, iff_false]; omega
theorem add_two_eq_self (a : Nat) : (a + 1 + 1 = a) = False := by
  simp only [eq_iff_iff, iff_false]; omega

attribute [-simp] Int.natCast_add Int.natCast_mul
attribute [local simp] Int.natCast_nonneg Int.natCast_inj pull_add_one pull_sub_one
  pull_add_two_sub_one self_eq_add_two add_two_eq_self

/-! ## What the program keeps in its registers -/

/-- The values of the number variables, by name. -/
structure Vars where
  n : Nat
  m : Nat
  ts : Nat
  ss : Nat
  sp : Nat
  tp : Nat
  q : Nat
  sa : Nat
  sb : Nat
  base : Nat
  diag : Nat
  left : Nat
  up : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  r : Nat
  bit : Nat
  p : Nat

/-- The registers hold `v`, the vectors are `H`, `dv` holds `A`, and `zero` and `one`
hold 0 and 1. -/
structure Is (H : List (List Bool)) (A : Val) (v : Vars) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = H
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num (v.n : Int)
  r2 : s.regs 2 = .num (v.m : Int)
  r3 : s.regs 3 = .num (v.ts : Int)
  r4 : s.regs 4 = .num (v.ss : Int)
  r5 : s.regs 5 = A
  r6 : s.regs 6 = .num (v.sp : Int)
  r7 : s.regs 7 = .num (v.tp : Int)
  r8 : s.regs 8 = .num (v.q : Int)
  r9 : s.regs 9 = .num (v.sa : Int)
  r10 : s.regs 10 = .num (v.sb : Int)
  r11 : s.regs 11 = .num (v.base : Int)
  r12 : s.regs 12 = .num (v.diag : Int)
  r13 : s.regs 13 = .num (v.left : Int)
  r14 : s.regs 14 = .num (v.up : Int)
  r15 : s.regs 15 = .num (v.c1 : Int)
  r16 : s.regs 16 = .num (v.c2 : Int)
  r17 : s.regs 17 = .num (v.c3 : Int)
  r18 : s.regs 18 = .num (v.r : Int)
  r19 : s.regs 19 = .num (v.bit : Int)
  r20 : s.regs 20 = .num 0
  r21 : s.regs 21 = .num 1
  r22 : s.regs 22 = .num (v.p : Int)

theorem Is.tick {H : List (List Bool)} {A : Val} {v : Vars} {s : State} (h : Is H A v s)
    (k : Nat) : Is H A v (Lang.tick s k) := by
  cases h; constructor <;> simp_all

/-- Rebuilding `up` from `diag` and the step stored at `P`, `P + 1`: `a` is the entry
that the stored step and `diag` give. -/
theorem colA1_spec {X V : List Bool} {v : Vars} {s : State} {P a : Nat} {c0 c1 : Bool}
    (hs : Is [X, V] (.vec 1) v s) (hP : v.tp = P + 2) (h0 : V[P]? = some c0)
    (h1 : V[P + 1]? = some c1)
    (ha : if c0 then a = v.diag else if c1 then a + 1 = v.diag else a = v.diag + 1) :
    ∃ u, Big (Stmt.block colA1) s u ∧
      Is [X, V] (.vec 1)
        { v with tp := P, q := P + 1, up := a, bit := (if c0 || c1 then 1 else 0) } u ∧
      u.steps ≤ s.steps + 11 := by
  cases hs
  cases c0 <;> cases c1 <;> simp at ha
  all_goals
    cases hu : ev (Stmt.block colA1) s with
    | none =>
      exfalso
      simp_all [ev, colA1, upIf, Stmt.block, Stmt.rep, exec, State.next, State.cells?, setReg, tick]
    | some u =>
      refine ⟨u, ev_sound _ _ _ hu, ?_⟩
      simp_all [ev, colA1, upIf, Stmt.block, Stmt.rep, exec, State.next, State.cells?, setReg, tick]
      subst hu
      refine ⟨?_, ?_⟩
      · constructor <;> simp_all [setReg] <;> omega
      · simp


theorem colA2_spec {X V : List Bool} {v : Vars} {s : State} {P : Nat} {e0 e1 f0 f1 : Bool}
    (hs : Is [X, V] (.vec 1) v s) (hP : v.tp = P) (hq : v.q = P + 1) (h0 : X[P]? = some e0)
    (h1 : X[P + 1]? = some e1) (ha : v.sa = if f0 then 1 else 0)
    (hb : v.sb = if f1 then 1 else 0) :
    ∃ u, Big (Stmt.block colA2) s u ∧
      Is [X, V] (.vec 1) { v with
        c3 := v.diag + (if e0 = f0 ∧ e1 = f1 then 0 else 1)
        bit := (if (if e0 = f0 then e1 else e0) then 1 else 0) } u ∧
      u.steps ≤ s.steps + 7 := by
  cases hs
  cases e0 <;> cases e1 <;> cases f0 <;> cases f1
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true] at ha hb
  all_goals
    cases hu : ev (Stmt.block colA2) s with
    | none =>
      exfalso
      simp [ev, colA2, costIf, Stmt.block, exec, State.next, State.cells?, setReg, tick, *] at hu
    | some u =>
      refine ⟨u, ev_sound _ _ _ hu, ?_⟩
      simp [ev, colA2, costIf, Stmt.block, exec, State.next, State.cells?, setReg, tick, *] at hu
      subst hu
      refine ⟨?_, ?_⟩
      · constructor <;> simp [setReg, *] <;> omega
      · simp

/-- The other two candidates, and `r` from 0. -/
theorem colA3_spec {H : List (List Bool)} {v : Vars} {s : State} (hs : Is H (.vec 1) v s) :
    ∃ u, Big (Stmt.block colA3) s u ∧
      Is H (.vec 1) { v with c1 := v.up + 1, c2 := v.left + 1, r := 0 } u ∧
      u.steps = s.steps + 5 := by
  cases hs
  cases hu : ev (Stmt.block colA3) s with
  | none =>
    exfalso
    simp_all [ev, colA3, Stmt.block, exec, State.next, State.cells?, setReg, tick]
  | some u =>
    refine ⟨u, ev_sound _ _ _ hu, ?_⟩
    simp_all [ev, colA3, Stmt.block, exec, State.next, State.cells?, setReg, tick]
    subst hu
    refine ⟨?_, ?_⟩
    · constructor <;> simp_all [setReg] <;> omega
    · simp <;> omega

/-- Storing the step from `left` to `r` at `P`, `P + 1`, and moving on. -/
theorem colB_spec {X V : List Bool} {v : Vars} {s : State} {P : Nat}
    (hs : Is [X, V] (.vec 1) v s) (hP : v.tp = P) (hq : v.q = P + 1) (hl : P + 1 < V.length)
    (hc2 : v.c2 = v.left + 1) (hr : v.r = v.left + 1 ∨ v.r = v.left ∨ v.left = v.r + 1) :
    ∃ u, Big (Stmt.block colB) s u ∧
      Is [X, (V.set P (decide (v.r = v.left))).set (P + 1) (decide (v.r + 1 = v.left))] (.vec 1)
        { v with diag := v.up, left := v.r } u ∧
      u.steps ≤ s.steps + 8 := by
  have hl0 : P < V.length := by omega
  cases hs
  rcases hr with hr | hr | hr
  all_goals
    cases hu : ev (Stmt.block colB) s with
    | none =>
      exfalso
      simp [ev, colB, writeIf, Stmt.block, exec, State.next, State.cells?, setReg, tick, *] at hu
    | some u =>
      refine ⟨u, ev_sound _ _ _ hu, ?_⟩
      simp [ev, colB, writeIf, Stmt.block, exec, State.next, State.cells?, setReg, tick, *] at hu
      subst hu
      refine ⟨?_, ?_⟩
      · constructor <;> simp [setReg, *] <;> omega
      · simp

/-- `find-min` counts `r` up to the least of the three candidates. -/
theorem findMin_spec {H : List (List Bool)} {μ : Nat} : ∀ (d : Nat) (v : Vars) (s : State),
    Is H (.vec 1) v s → min (min v.c1 v.c2) v.c3 = μ → v.r + d = μ →
    ∃ u, Big findMin s u ∧ Is H (.vec 1) { v with r := μ } u ∧
      u.steps ≤ s.steps + 5 * d + 5 := by
  intro d
  induction d with
  | zero =>
    intro v s hs hμ hd
    subst hμ
    have e : { v with r := min (min v.c1 v.c2) v.c3 } = v := by
      cases v; simp only [Nat.add_zero] at hd ⊢; rw [hd]
    rw [e]
    have h1 := (hs.tick 1).r18
    have h2 := ((hs.tick 1).tick 1).r18
    by_cases e1 : v.r = v.c1
    · refine ⟨_, Big.fix_done (Big.ite_ne_false hs.r18 hs.r15 (by omega) (Big.skip _)),
        hs.tick 1, by simp⟩
    by_cases e2 : v.r = v.c2
    · refine ⟨_, Big.fix_done (Big.ite_ne_true hs.r18 hs.r15 (by omega)
        (Big.ite_ne_false h1 (hs.tick 1).r16 (by omega) (Big.skip _))),
        ((hs.tick 1).tick 1).tick 1, by simp⟩
    have e3 : v.r = v.c3 := by omega
    refine ⟨_, Big.fix_done (Big.ite_ne_true hs.r18 hs.r15 (by omega)
      (Big.ite_ne_true h1 (hs.tick 1).r16 (by omega)
        (Big.ite_ne_false h2 ((hs.tick 1).tick 1).r17 (by omega) (Big.skip _)))),
      ((((hs.tick 1).tick 1).tick 1).tick 1).tick 1, by simp⟩
  | succ d ih =>
    intro v s hs hμ hd
    subst hμ
    have hs3 := ((hs.tick 1).tick 1).tick 1
    let u := exec (Op.inc 18).instr (Lang.tick (Lang.tick (Lang.tick s 1) 1) 1)
    have hu : Is H (.vec 1) { v with r := v.r + 1 } u := by
      cases hs; constructor <;> simp [u, exec, State.next, setReg, *]
    have hbody : BigK (.ite (.ne 18 15) (.ite (.ne 18 16) (.ite (.ne 18 17)
        (.seq (.op (.inc 18)) .again) .skip) .skip) .skip) s (Lang.tick u 1) true :=
      BigK.ite_ne_true hs.r18 hs.r15 (by omega) (BigK.ite_ne_true (hs.tick 1).r18
        (hs.tick 1).r16 (by omega) (BigK.ite_ne_true ((hs.tick 1).tick 1).r18
          ((hs.tick 1).tick 1).r17 (by omega)
          (BigK.seq (BigK.op _ _ (by cases hs; simp [exec, State.next, *]))
            (BigK.again _ hu.status))))
    obtain ⟨t, ht, ht1, hts⟩ := ih _ _ (hu.tick 1) rfl (by simp; omega)
    refine ⟨t, Big.fix_again hbody ht, ht1, ?_⟩
    have : u.steps = s.steps + 4 := by simp [u, exec, State.next, hs.r18]
    simp only [Lang.tick_steps] at hts; omega

/-! ## The table, as the vector `dv` holds it -/

/-- Column `j`'s cells hold the step from `b` (column `j + 1`) to `a` (column `j`). -/
def Col (V : List Bool) (ts j a b : Nat) : Prop :=
  V[ts + 2 * j]? = some (decide (a = b)) ∧ V[ts + 2 * j + 1]? = some (decide (a + 1 = b))

/-- What holds while `columns` works on row `i` at column `J`: the columns from `J` on hold
row `i`, those before it still the row below, and `a` is `s`'s letter `i`. -/
structure ColsAt (s t : List Nat) (i J a : Nat) (V : List Bool) (v : Vars) : Prop where
  n : v.n = 3 * s.length + 1 + 2 * t.length
  m : v.m = s.length
  ts : v.ts = 3 * s.length + 1
  ss : v.ss = s.length + 1
  sp : v.sp = s.length + 1 + 2 * i
  sa : v.sa = if a % 2 = 1 then 1 else 0
  sb : v.sb = if a / 2 % 2 = 1 then 1 else 0
  base : v.base = s.length - i
  tp : v.tp = 3 * s.length + 1 + 2 * J
  diag : v.diag = D s t (i + 1) J
  left : v.left = D s t i J
  len : V.length = 3 * s.length + 1 + 2 * t.length
  cols : ∀ j < t.length, Col V (3 * s.length + 1) j (D s t (if j < J then i + 1 else i) j)
    (D s t (if j < J then i + 1 else i) (j + 1))

/-- One round of `columns`, before it calls itself. -/
def colRound : Stmt :=
  .ite (.ne 7 3) (Stmt.block (colA1 ++ colA2 ++ colA3 ++ findMin :: colB ++ [.again])) .skip

theorem columns_eq : columns = .fix colRound := rfl

/-- One round of `columns`: entry `J` of row `i`. -/
theorem col_round {s t : List Nat} (hs4 : ∀ a ∈ s, a < 4) (ht4 : ∀ b ∈ t, b < 4) {i J a : Nat}
    {V : List Bool} {v : Vars} {st : State} (hi : i < s.length) (ha : s[i]? = some a)
    (hJ : J < t.length) (hc : ColsAt s t i (J + 1) a V v)
    (hst : Is [input s t, V] (.vec 1) v st) :
    ∃ u V' v', BigK colRound st u true ∧ Is [input s t, V'] (.vec 1) v' u ∧
      ColsAt s t i J a V' v' ∧ u.steps ≤ st.steps + 5 * (s.length + t.length) + 43 := by
  -- where column J's cells are
  have hai : s[i] = a := by rw [List.getElem?_eq_getElem hi] at ha; simpa using ha
  have hP : v.tp = (3 * s.length + 1 + 2 * J) + 2 := by rw [hc.tp]; omega
  obtain ⟨hV0, hV1⟩ := hc.cols J hJ
  simp only [show J < J + 1 from Nat.lt_succ_self J, ite_true] at hV0 hV1
  -- the entry above, rebuilt from `diag`
  have hup := step_cases (D_le_succ s t (i + 1) J hJ) (D_succ_le s t (i + 1) J hJ)
  obtain ⟨u1, hu1, hi1, hs1⟩ := colA1_spec (a := D s t (i + 1) J) (hst.tick 1) hP hV0 hV1
    (by rw [hc.diag]; exact hup)
  -- the cost of the letters
  obtain ⟨hx0, hx1⟩ := input_t (s := s) hJ
  obtain ⟨u2, hu2, hi2, hs2⟩ := colA2_spec (f0 := decide (a % 2 = 1)) (f1 := decide (a / 2 % 2 = 1))
    hi1 rfl rfl hx0 hx1 (by simp [hc.sa]) (by simp [hc.sb])
  rw [cost_eq (hs4 a (List.mem_of_getElem? ha)) (ht4 _ (List.getElem_mem hJ))] at hi2
  -- the other two candidates
  obtain ⟨u3, hu3, hi3, hs3⟩ := colA3_spec hi2
  -- their least
  have hmu : min (min (D s t (i + 1) J + 1) (v.left + 1)) (v.diag + if a = t[J] then 0 else 1) =
      D s t i J := by
    rw [D_step hi hJ, hai, hc.diag, hc.left]
  obtain ⟨u4, hu4, hi4, hs4'⟩ := findMin_spec (μ := D s t i J) (D s t i J) _ _ hi3 hmu
    (Nat.zero_add _)
  -- the step from `left`
  have hr1 := D_le_succ s t i J hJ
  have hr2 := D_succ_le s t i J hJ
  have hlen : 3 * s.length + 1 + 2 * J + 1 < V.length := by rw [hc.len]; omega
  obtain ⟨u5, hu5, hi5, hs5⟩ := colB_spec hi4 rfl rfl hlen rfl (by simp only; rw [hc.left]; omega)
  have e : colA1 ++ colA2 ++ colA3 ++ findMin :: colB ++ [.again] =
      (colA1 ++ colA2 ++ colA3 ++ findMin :: colB) ++ [.again] := by simp
  refine ⟨Lang.tick u5 1, _, _, ?_, hi5.tick 1, ?_, ?_⟩
  · unfold colRound
    rw [e]
    exact BigK.ite_ne_true hst.r7 hst.r3 (by rw [hP, hc.ts]; omega)
      (BigK.block_snoc (Big.block_append hu1 (Big.block_append hu2 (Big.block_append hu3
        (Big.block_cons hu4 hu5)))) (BigK.again _ hi5.status))
  · refine ⟨hc.n, hc.m, hc.ts, hc.ss, hc.sp, hc.sa, hc.sb, hc.base, rfl, rfl, rfl, ?_, ?_⟩
    · simp [hc.len]
    · intro j hj
      obtain ⟨g0, g1⟩ := col_set (j := j)
        (c0 := decide (D s t i J = v.left)) (c1 := decide (D s t i J + 1 = v.left)) hlen
      unfold Col
      simp only at g0 g1 ⊢
      rw [g0, g1]
      by_cases e : j = J
      · subst e; simp [hc.left]
      · obtain ⟨k0, k1⟩ := hc.cols j hj
        have e' : (if j < J + 1 then i + 1 else i) = (if j < J then i + 1 else i) := by
          by_cases h : j < J
          · simp [h, show j < J + 1 by omega]
          · simp [h, show ¬ j < J + 1 by omega]
        rw [e'] at k0 k1
        simp only [e, ite_false]
        exact ⟨k0, k1⟩
  · have := D_le s t i J
    simp only [Lang.tick_steps] at hs1 hs2 hs3 hs4' hs5 ⊢
    omega

/-- `columns` works out row `i` from column `J` down to column 0. -/
theorem col_loop {s t : List Nat} (hs4 : ∀ a ∈ s, a < 4) (ht4 : ∀ b ∈ t, b < 4) {i a : Nat}
    (hi : i < s.length) (ha : s[i]? = some a) :
    ∀ (J : Nat) (V : List Bool) (v : Vars) (st : State), J ≤ t.length → ColsAt s t i J a V v →
      Is [input s t, V] (.vec 1) v st →
      ∃ u V' v', Big columns st u ∧ Is [input s t, V'] (.vec 1) v' u ∧ ColsAt s t i 0 a V' v' ∧
        u.steps ≤ st.steps + J * (5 * (s.length + t.length) + 43) + 1 := by
  intro J
  induction J with
  | zero =>
    intro V v st _ hc hst
    refine ⟨Lang.tick st 1, V, v, Big.fix_done (Big.ite_ne_false hst.r7 hst.r3 ?_ (Big.skip _)),
      hst.tick 1, hc, by simp⟩
    simp [hc.tp, hc.ts]
  | succ J ih =>
    intro V v st hJ hc hst
    obtain ⟨u, V1, v1, hu, hi1, hc1, hs1⟩ := col_round hs4 ht4 hi ha (by omega) hc hst
    obtain ⟨w, V2, v2, hw, hi2, hc2, hs2⟩ := ih V1 v1 u (by omega) hc1 hi1
    refine ⟨w, V2, v2, Big.fix_again hu hw, hi2, hc2, ?_⟩
    rw [Nat.succ_mul]; omega

/-- The start of a row: move `sp` to the letter, read its bits, and start the column loop
at the last column. -/
theorem rowA_spec {X V : List Bool} {v : Vars} {s : State} {P : Nat} {e0 e1 : Bool}
    (hs : Is [X, V] (.vec 1) v s) (hP : v.sp = P + 2) (h0 : X[P]? = some e0)
    (h1 : X[P + 1]? = some e1) :
    ∃ u, Big (Stmt.block rowA) s u ∧
      Is [X, V] (.vec 1) { v with
        sp := P
        q := P + 1
        sa := if e0 then 1 else 0
        sb := if e1 then 1 else 0
        diag := v.base
        base := v.base + 1
        left := v.base + 1
        tp := v.n } u ∧
      u.steps = s.steps + 10 := by
  cases hs
  cases e0 <;> cases e1
  all_goals
    cases hu : ev (Stmt.block rowA) s with
    | none =>
      exfalso
      simp [ev, rowA, Stmt.block, Stmt.rep, exec, State.next, State.cells?, setReg, tick, *] at hu
    | some u =>
      refine ⟨u, ev_sound _ _ _ hu, ?_⟩
      simp [ev, rowA, Stmt.block, Stmt.rep, exec, State.next, State.cells?, setReg, tick, *] at hu
      subst hu
      refine ⟨?_, ?_⟩
      · constructor <;> simp [setReg, *] <;> omega
      · simp <;> omega

/-- What holds between rows: the vector holds row `I`. -/
structure RowsAt (s t : List Nat) (I : Nat) (V : List Bool) (v : Vars) : Prop where
  n : v.n = 3 * s.length + 1 + 2 * t.length
  m : v.m = s.length
  ts : v.ts = 3 * s.length + 1
  ss : v.ss = s.length + 1
  sp : v.sp = s.length + 1 + 2 * I
  base : v.base = s.length - I
  left : v.left = D s t I 0
  len : V.length = 3 * s.length + 1 + 2 * t.length
  cols : ∀ j < t.length, Col V (3 * s.length + 1) j (D s t I j) (D s t I (j + 1))

/-- One round of `rows`, before it calls itself. -/
def rowRound : Stmt := .ite (.ne 6 4) (Stmt.block (rowA ++ [columns, .again])) .skip

theorem rows_eq : rows = .fix rowRound := rfl

/-- One round of `rows`: row `i`, from the row below. -/
theorem row_round {s t : List Nat} (hs4 : ∀ a ∈ s, a < 4) (ht4 : ∀ b ∈ t, b < 4) {i : Nat}
    {V : List Bool} {v : Vars} {st : State} (hi : i < s.length) (hr : RowsAt s t (i + 1) V v)
    (hst : Is [input s t, V] (.vec 1) v st) :
    ∃ u V' v', BigK rowRound st u true ∧ Is [input s t, V'] (.vec 1) v' u ∧ RowsAt s t i V' v' ∧
      u.steps ≤ st.steps + t.length * (5 * (s.length + t.length) + 43) + 13 := by
  obtain ⟨a, ha⟩ : ∃ a, s[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
  have hai : s[i] = a := by rw [List.getElem?_eq_getElem hi] at ha; simpa using ha
  obtain ⟨hx0, hx1⟩ := input_s (t := t) hi
  rw [hai] at hx0 hx1
  have hP : v.sp = (s.length + 1 + 2 * i) + 2 := by rw [hr.sp]; omega
  obtain ⟨u1, hu1, hi1, hs1⟩ := rowA_spec (hst.tick 1) hP hx0 hx1
  have hc : ColsAt s t i t.length a V { v with
      sp := s.length + 1 + 2 * i
      q := s.length + 1 + 2 * i + 1
      sa := if decide (a % 2 = 1) then 1 else 0
      sb := if decide (a / 2 % 2 = 1) then 1 else 0
      diag := v.base
      base := v.base + 1
      left := v.base + 1
      tp := v.n } := by
    refine ⟨hr.n, hr.m, hr.ts, hr.ss, rfl, by simp, by simp, ?_, ?_, ?_, ?_, hr.len, ?_⟩
    · simp only [hr.base]; omega
    · simp only [hr.n]
    · simp only [hr.base, D_last_col] <;> omega
    · simp only [hr.base, D_last_col] <;> omega
    · intro j hj
      simpa [hj] using hr.cols j hj
  obtain ⟨u2, V2, v2, hu2, hi2, hc2, hs2⟩ := col_loop hs4 ht4 hi ha _ _ _ _ (Nat.le_refl _) hc hi1
  refine ⟨Lang.tick u2 1, V2, v2, ?_, hi2.tick 1, ?_, ?_⟩
  · have e : rowA ++ [columns, .again] = (rowA ++ [columns]) ++ [.again] := by simp
    unfold rowRound
    rw [e]
    exact BigK.ite_ne_true hst.r6 hst.r4 (by rw [hr.sp, hr.ss]; omega)
      (BigK.block_snoc (Big.block_append hu1 (Big.block_cons hu2 (Big.block_nil _)))
        (BigK.again _ hi2.status))
  · exact ⟨hc2.n, hc2.m, hc2.ts, hc2.ss, hc2.sp, hc2.base, hc2.left, hc2.len,
      fun j hj => by simpa using hc2.cols j hj⟩
  · simp only [Lang.tick_steps] at hs1 hs2 ⊢
    omega

/-- `rows` works out the rows from row `I - 1` up to row 0. -/
theorem rows_loop {s t : List Nat} (hs4 : ∀ a ∈ s, a < 4) (ht4 : ∀ b ∈ t, b < 4) :
    ∀ (I : Nat) (V : List Bool) (v : Vars) (st : State), I ≤ s.length → RowsAt s t I V v →
      Is [input s t, V] (.vec 1) v st →
      ∃ u V' v', Big rows st u ∧ Is [input s t, V'] (.vec 1) v' u ∧ v'.left = D s t 0 0 ∧
        u.steps ≤ st.steps + I * (t.length * (5 * (s.length + t.length) + 43) + 13) + 1 := by
  intro I
  induction I with
  | zero =>
    intro V v st _ hr hst
    refine ⟨Lang.tick st 1, V, v, Big.fix_done (Big.ite_ne_false hst.r6 hst.r4 ?_ (Big.skip _)),
      hst.tick 1, hr.left, by simp⟩
    simp [hr.sp, hr.ss]
  | succ I ih =>
    intro V v st hI hr hst
    obtain ⟨u, V1, v1, hu, hi1, hr1, hs1⟩ := row_round hs4 ht4 (by omega) hr hst
    obtain ⟨w, V2, v2, hw, hi2, hl2, hs2⟩ := ih V1 v1 u (by omega) hr1 hi1
    refine ⟨w, V2, v2, Big.fix_again hu hw, hi2, hl2, ?_⟩
    rw [Nat.succ_mul]; omega

/-! ## Before the rows -/

/-- The definitions: every variable 0, but `n` the row's length, `ts` 1 and `one` 1. -/
theorem defs_spec (X : List Bool) :
    ∃ u, Big (Stmt.block defs) (rowInit X) u ∧
      Is [X] (.num 0) ⟨X.length, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ u ∧
      u.steps = 22 := by
  cases hu : ev (Stmt.block defs) (rowInit X) with
  | none =>
    exfalso
    simp [ev, defs, Stmt.block, exec, State.next, State.cells?, setReg, rowInit, State.init,
      rowRegs] at hu
  | some u =>
    refine ⟨u, ev_sound _ _ _ hu, ?_⟩
    simp [ev, defs, Stmt.block, exec, State.next, State.cells?, setReg, rowInit, State.init,
      rowRegs] at hu
    subst hu
    refine ⟨?_, ?_⟩
    · constructor <;> simp [setReg, rowRegs]
    · simp

/-- `count-s` counts the leading 1s, and `ts` goes up by 3 with each. -/
theorem countS_spec {s t : List Nat} {A : Val} : ∀ (d : Nat) (v : Vars) (st : State),
    v.m + d = s.length → v.ts = 3 * v.m + 1 → Is [input s t] A v st →
    ∃ u, Big countS st u ∧
      Is [input s t] A { v with m := s.length, ts := 3 * s.length + 1, bit := 0 } u ∧
      u.steps = st.steps + 7 * d + 3 := by
  intro d
  induction d with
  | zero =>
    intro v st hd hts hst
    have hx := input_m s t
    have hm : v.m = s.length := by omega
    have hr : Big (.op (.read 19 0 2)) st (exec (Op.read 19 0 2).instr st) := by
      apply Big.op; cases hst; simp [exec, State.cells?, State.next, *]
    have h19 : (exec (Op.read 19 0 2).instr st).regs 19 = .num 0 := by
      cases hst; simp [exec, State.cells?, State.next, setReg, *]
    have h21 : (exec (Op.read 19 0 2).instr st).regs 21 = .num 1 := by
      cases hst; simp [exec, State.cells?, State.next, setReg, *]
    refine ⟨_, Big.fix_done (Big.seq hr (Big.ite_eq_false h19 h21 (by decide) (Big.skip _))),
      ?_, ?_⟩
    · cases hst; constructor <;> simp [exec, State.cells?, State.next, setReg, *] <;> omega
    · cases hst; simp [exec, State.cells?, State.next, setReg, *]
  | succ d ih =>
    intro v st hd hts hst
    have hx := input_lt (t := t) (show v.m < s.length by omega)
    have hr : Big (.op (.read 19 0 2)) st (exec (Op.read 19 0 2).instr st) := by
      apply Big.op; cases hst; simp [exec, State.cells?, State.next, *]
    have h19 : (exec (Op.read 19 0 2).instr st).regs 19 = .num 1 := by
      cases hst; simp [exec, State.cells?, State.next, setReg, *]
    have h21 : (exec (Op.read 19 0 2).instr st).regs 21 = .num 1 := by
      cases hst; simp [exec, State.cells?, State.next, setReg, *]
    have hi : Is [input s t] A { v with bit := 1 } (Lang.tick (exec (Op.read 19 0 2).instr st) 1) := by
      cases hst; constructor <;> simp [exec, State.cells?, State.next, setReg, *]
    have hs2 : (Lang.tick (exec (Op.read 19 0 2).instr st) 1).steps = st.steps + 2 := by
      cases hst; simp [exec, State.cells?, State.next, *]
    generalize hw : Lang.tick (exec (Op.read 19 0 2).instr st) 1 = w at hi hs2
    cases hu : ev (.seq (.op (.inc 2)) (Stmt.rep 3 (.op (.inc 3)))) w with
    | none =>
      exfalso
      cases hi
      simp [ev, Stmt.rep, exec, State.next, setReg, *] at hu
    | some u =>
      have hb := ev_sound _ _ _ hu
      have hiu : Is [input s t] A { v with bit := 1, m := v.m + 1, ts := v.ts + 3 } u ∧
          u.steps = st.steps + 6 := by
        cases hi
        simp [ev, Stmt.rep, exec, State.next, setReg, *] at hu
        subst hu
        refine ⟨?_, ?_⟩
        · constructor <;> simp [setReg, *] <;> omega
        · simp [hs2]
      obtain ⟨hiu, hus⟩ := hiu
      subst hw
      cases hb with
      | seq hb1 hb2 =>
      have hbody : BigK (.seq (.op (.read 19 0 2)) (.ite (.eq 19 21)
          (.seq (.op (.inc 2)) (.seq (Stmt.rep 3 (.op (.inc 3))) .again)) .skip)) st
          (Lang.tick u 1) true :=
        BigK.seq hr (BigK.ite_eq_true h19 h21 rfl (BigK.seq hb1 (BigK.seq hb2
          (BigK.again _ hiu.status))))
      obtain ⟨w, hw, hiw, hws⟩ := ih _ _ (by simp; omega) (by simp; omega) (hiu.tick 1)
      exact ⟨w, Big.fix_again hbody hw, hiw, by simp at hws; omega⟩

/-- `ss` and `sp`, and `p` at the start of `t`. -/
theorem mid_spec {H : List (List Bool)} {v : Vars} {st : State} (hst : Is H (.num 0) v st) :
    ∃ u, Big (Stmt.block [.seq (.op (.copy 4 2)) (.op (.inc 4)), .op (.copy 6 3), .op (.copy 22 3)])
      st u ∧ Is H (.num 0) { v with ss := v.m + 1, sp := v.ts, p := v.ts } u ∧
      u.steps = st.steps + 4 := by
  cases hst
  cases hu : ev (Stmt.block [.seq (.op (.copy 4 2)) (.op (.inc 4)), .op (.copy 6 3),
      .op (.copy 22 3)]) st with
  | none =>
    exfalso
    simp [ev, Stmt.block, exec, State.next, setReg, *] at hu
  | some u =>
    refine ⟨u, ev_sound _ _ _ hu, ?_⟩
    simp [ev, Stmt.block, exec, State.next, setReg, *] at hu
    subst hu
    refine ⟨?_, ?_⟩
    · constructor <;> simp [setReg, *]
    · simp

/-- `count-t` walks `p` over `t`'s letters, two cells at a time, and counts them in
`left`. -/
theorem countT_spec {H : List (List Bool)} {A : Val} : ∀ (d : Nat) (v : Vars) (st : State),
    v.p + 2 * d = v.n → Is H A v st →
    ∃ u, Big countT st u ∧ Is H A { v with p := v.n, left := v.left + d } u ∧
      u.steps = st.steps + 5 * d + 1 := by
  intro d
  induction d with
  | zero =>
    intro v st hd hst
    have e : { v with p := v.n, left := v.left + 0 } = v := by
      cases v; simp only [Nat.mul_zero, Nat.add_zero] at hd ⊢; rw [hd]
    rw [e]
    exact ⟨_, Big.fix_done (Big.ite_ne_false hst.r22 hst.r1 (by simp; omega) (Big.skip _)),
      hst.tick 1, by simp⟩
  | succ d ih =>
    intro v st hd hst
    have hi := hst.tick 1
    have hs1 : (Lang.tick st 1).steps = st.steps + 1 := rfl
    generalize hw : Lang.tick st 1 = w at hi hs1
    cases hu : ev (.seq (Stmt.rep 2 (.op (.inc 22))) (.op (.inc 13))) w with
    | none =>
      exfalso
      cases hi
      simp [ev, Stmt.rep, exec, State.next, setReg, *] at hu
    | some u =>
      have hb := ev_sound _ _ _ hu
      have hiu : Is H A { v with p := v.p + 2, left := v.left + 1 } u ∧
          u.steps = st.steps + 4 := by
        cases hi
        simp [ev, Stmt.rep, exec, State.next, setReg, *] at hu
        subst hu
        refine ⟨?_, ?_⟩
        · constructor <;> simp [setReg, *] <;> omega
        · simp [hs1]
      obtain ⟨hiu, hus⟩ := hiu
      subst hw
      cases hb with
      | seq hb1 hb2 =>
      have hbody : BigK (.ite (.ne 22 1)
          (.seq (Stmt.rep 2 (.op (.inc 22))) (.seq (.op (.inc 13)) .again)) .skip) st
          (Lang.tick u 1) true :=
        BigK.ite_ne_true hst.r22 hst.r1 (by simp; omega) (BigK.seq hb1 (BigK.seq hb2
          (BigK.again _ hiu.status)))
      obtain ⟨w, hw, hiw, hws⟩ := ih _ _ (by simp; omega) (hiu.tick 1)
      refine ⟨w, Big.fix_again hbody hw, ?_, by simp at hws; omega⟩
      have e : v.left + 1 + d = v.left + (d + 1) := by omega
      simpa [e] using hiw

/-- `(set! dv (make-vector n 0))`. -/
theorem mkvec_spec {X : List Bool} {v : Vars} {st : State} (hst : Is [X] (.num 0) v st) :
    Big (.op (.mkvec 5 1)) st (exec (Op.mkvec 5 1).instr st) ∧
      Is [X, List.replicate v.n false] (.vec 1) v (exec (Op.mkvec 5 1).instr st) ∧
      (exec (Op.mkvec 5 1).instr st).steps = st.steps + 1 + 2 * v.n := by
  cases hst
  refine ⟨Big.op _ _ (by simp [exec, State.next, *]), ?_, by simp [exec, State.next, *]; omega⟩
  constructor <;> simp [exec, State.next, setReg, *]

/-! ## The whole program -/

/-- A fresh vector of 0s holds the last row, where each step is +1. -/
theorem last_row_cols (s t : List Nat) :
    ∀ j < t.length, Col (List.replicate (3 * s.length + 1 + 2 * t.length) false)
      (3 * s.length + 1) j (D s t s.length j) (D s t s.length (j + 1)) := by
  intro j hj
  simp only [Col, D_last_row]
  refine ⟨?_, ?_⟩ <;> rw [List.getElem?_replicate] <;> simp <;> omega

/-- The whole program, on two strands of letters below 4. -/
theorem main_spec (s t : List Nat) (hs4 : ∀ a ∈ s, a < 4) (ht4 : ∀ b ∈ t, b < 4) :
    ∃ u, Big reference.main (init s t) u ∧ u.regs 0 = .num (distance s t : Int) ∧
      u.steps + 1 ≤ 36 + 26 * s.length + 9 * t.length +
        s.length * (t.length * (5 * (s.length + t.length) + 43)) := by
  have hL := length_input s t
  obtain ⟨u0, hu0, hi0, hs0⟩ := defs_spec (input s t)
  obtain ⟨u1, hu1, hi1, hs1⟩ := countS_spec s.length _ _ (by simp) (by simp) hi0
  obtain ⟨u2, hu2, hi2, hs2⟩ := mid_spec hi1
  obtain ⟨u3, hu3, hi3, hs3⟩ := countT_spec t.length _ _ (by simp; omega) hi2
  obtain ⟨hu4, hi4, hs4'⟩ := mkvec_spec hi3
  have hr : RowsAt s t s.length (List.replicate (input s t).length false)
      ⟨(input s t).length, s.length, 3 * s.length + 1, s.length + 1, 3 * s.length + 1, 0, 0, 0, 0,
        0, 0, 0 + t.length, 0, 0, 0, 0, 0, 0, (input s t).length⟩ := by
    refine ⟨by simp [hL], rfl, rfl, rfl, by simp; omega, by simp, by simp [D_last_row],
      by simp [hL], by rw [hL]; exact last_row_cols s t⟩
  obtain ⟨u5, V5, v5, hu5, hi5, hl5, hs5⟩ := rows_loop hs4 ht4 _ _ _ _ (Nat.le_refl _) hr hi4
  refine ⟨exec (Op.copy 0 13).instr u5, ?_, ?_, ?_⟩
  · rw [reference_main, List.append_assoc]
    exact Big.seq (Big.block_append hu0 (Big.block_cons hu1 (Big.block_append (l₁ := [_, _, _]) hu2
      (Big.block_cons hu3 (Big.block_cons hu4 (Big.block_cons hu5 (Big.block_nil _)))))))
      (Big.op _ _ (by simp [exec, State.next, hi5.status]))
  · simp [exec, State.next, setReg, hi5.r13, hl5, D]
  · have : (exec (Op.copy 0 13).instr u5).steps = u5.steps + 1 := by simp [exec, State.next]
    rw [this]
    simp only at hs1 hs2 hs3 hs4' hs5
    rw [hL] at hs4'
    rw [Nat.mul_add] at hs5
    omega

/-- The reference program finds the distance of any two strands in at most
`5 n³ + 43 n² + 26 n + 36` steps, where `n` is the two strands' lengths together. -/
theorem reference_spec (s t : List Nat) (hs : ∀ a ∈ s, a < 4) (ht : ∀ b ∈ t, b < 4) :
    ∃ f, (run reference.code f (init s t)).status = .halted ∧
      (run reference.code f (init s t)).steps ≤
        5 * (s.length + t.length) ^ 3 + 43 * (s.length + t.length) ^ 2 +
          26 * (s.length + t.length) ^ 1 + 36 * (s.length + t.length) ^ 0 ∧
      Correct s t (run reference.code f (init s t)) := by
  obtain ⟨u, hu, hu0, hus⟩ := main_spec s t hs ht
  obtain ⟨f, hf, hfs, hfr, -, -⟩ := Program.run hu rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    generalize s.length = m at hus
    generalize t.length = k at hus
    have h1 : m * k ≤ (m + k) * (m + k) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : m * (k * (5 * (m + k) + 43)) = m * k * (5 * (m + k) + 43) := by
      rw [Nat.mul_assoc]
    have h3 : m * k * (5 * (m + k) + 43) ≤ (m + k) * (m + k) * (5 * (m + k) + 43) :=
      Nat.mul_le_mul_right _ h1
    have h4 : (m + k) * (m + k) * (5 * (m + k) + 43) = 5 * (m + k) ^ 3 + 43 * (m + k) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      grind
    simp only [Nat.pow_zero, Nat.pow_one, Nat.mul_one]
    omega
  · simp only [Correct, hfr, hu0]

end BetterBound.Problems.EditDistance
