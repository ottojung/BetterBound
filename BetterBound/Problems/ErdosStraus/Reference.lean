import BetterBound.Reader
import BetterBound.Problems.ErdosStraus.Pairs
namespace BetterBound.Problems.ErdosStraus

/-- The reference program. -/
def reference : Program := scheme! "
; n / d if d divides n, and 0 if not. count is how often d was taken away before
(define (divide n d count)
  (if (< n d)
      (if (= n 0) count 0)
      (divide (- n d) d (+ count 1))))

; find b and c with 1/b + 1/c = p/q. For each b, c is num/den, if that is a whole
; number, where num = q * b and den = p * b - q. When den is above q, c is below b
(define (find-b p q a b num den)
  (if (< q den)
      (vector)
      (let* ((c (if (< 0 den) (divide num den 0) 0)))
        (if (= c 0)
            (find-b p q a (+ b 1) (+ num q) (+ den p))
            (vector a b c)))))

; try a, a + 1, ..., n. What is left of 4/n after 1/a is p/q, where p = 4 * a - n
; and q = n * a
(define (find-a n a p q)
  (if (< n a)
      (vector)
      (let* ((answer (if (< 0 p) (find-b p q a 1 q (- p q)) (vector))))
        (if (= (vector-length answer) 0)
            (find-a n (+ a 1) (+ p 4) (+ q n))
            answer))))

(define (erdos-straus n)
  (find-a n 1 (- 4 n) n))"
end BetterBound.Problems.ErdosStraus
