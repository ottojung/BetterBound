import Trial.Rules
import Trial.Syntax
namespace Steps.Contains
def reference : Program := scheme! "
(define (scan bits i)
  (if (= i (vector-length bits))
      #f
      (if (vector-ref bits i)
          #t
          (scan bits (+ i 1)))))

(define (contains-one bits)
  (scan bits 0))"

/-- What a round costs on a vector of `n` cells: 16 steps, and two operations on
numbers up to `n`. -/
def round (n : Nat) : Nat := 16 + 2 * n.log2

theorem scan (x : List Bool) (k i t : Nat) (hk : i + k = x.length) :
    Calls reference 0 [.vec 0, .int i] ⟨[x.map .bool], t⟩ fun v s =>
      v = .bool ((x.drop i).contains true) ∧
        s.steps ≤ t + k * round x.length + x.length.log2 + 7 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i t with
  | zero =>
    enter
    simp [show i = x.length by omega] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hr : (k + 1) * round x.length = k * round x.length + (16 + 2 * x.length.log2) :=
      Nat.succ_mul ..
    have hc : (x.map Val.bool)[i]? = some (.bool x[i]) := by simp [hi]
    enter [hc]
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi]
    split
    · next h =>
      exact (ih (i + 1) _ (by omega) (shorter_log (by omega))).mono fun v s ⟨h1, h2⟩ =>
        ⟨by rw [h1, h]; simp, by omega⟩
    · next h =>
      have h : x[i] = true := by simpa using h
      exact ⟨by rw [h]; simp, by omega⟩

theorem spec (x : List Bool) : Calls reference 1 [.vec 0] ⟨[x.map .bool], 0⟩ fun v s =>
    v = .bool (x.contains true) ∧
      s.steps ≤ x.length * round x.length + x.length.log2 + 8 := by
  enter
  exact (scan x x.length 0 _ (by omega)).mono fun v s ⟨h1, h2⟩ => ⟨by simpa using h1, by omega⟩
end Steps.Contains

#eval IO.println Steps.Contains.reference.text
#eval Steps.Contains.reference.size
example : Steps.Contains.reference.valid = true := by decide +kernel
