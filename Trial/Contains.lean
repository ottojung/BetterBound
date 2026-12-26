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

theorem scan (x : List Bool) (k i t : Nat) (hk : i + k = x.length) :
    Calls reference 0 [.vec 0, .int i] ⟨[x.map .bool], t⟩ fun v s =>
      v = .bool ((x.drop i).contains true) ∧ s.steps ≤ t + 14 * k + 6 := by
  induction k generalizing i t with
  | zero =>
    enter
    simp [show i = x.length by omega]
  | succ k ih =>
    enter
    have hi : i < x.length := by omega
    have := ih (i + 1) (t + 14) (by omega)
    simp only [List.drop_eq_getElem_cons hi]
    cases h : x[i] <;> simp [h, hi, show i ≠ x.length by omega]
    · exact this.mono fun v s ⟨h1, h2⟩ => ⟨by simpa using h1, by omega⟩
    · omega

theorem spec (x : List Bool) : Calls reference 1 [.vec 0] ⟨[x.map .bool], 0⟩ fun v s =>
    v = .bool (x.contains true) ∧ s.steps ≤ 14 * x.length + 9 := by
  enter
  exact (scan x x.length 0 3 (by omega)).mono fun v s ⟨h1, h2⟩ => ⟨by simpa using h1, by omega⟩
end Steps.Contains

#eval IO.println Steps.Contains.reference.text
#eval Steps.Contains.reference.size
example : Steps.Contains.reference.valid = true := by decide +kernel
