import BetterBound.Reader
import BetterBound.Problems.ErdosStraus.Pairs
namespace BetterBound.Problems.ErdosStraus

def judge : Program := scheme! "
; total doubled once for each of the first i digits, plus y wherever a digit is #t
(define (multiply-digits digits i y total)
  (if (= i 0)
      total
      (multiply-digits digits (- i 1) y
        (if (vector-ref digits (- i 1))
            (+ (+ total total) y)
            (+ total total)))))

(define (multiply x y)
  (let* ((digits (number->vector x)))
    (multiply-digits digits (vector-length digits) y 0)))

; long division by d, one digit after another, the highest first
(define (divide-digits digits i d count rest)
  (if (= i 0)
      (vector count rest)
      (let* ((next (if (vector-ref digits (- i 1))
                       (+ (+ rest rest) 1)
                       (+ rest rest))))
        (if (< next d)
            (divide-digits digits (- i 1) d (+ count count) next)
            (divide-digits digits (- i 1) d (+ (+ count count) 1) (- next d))))))

; how often d fits into x, and the rest
(define (divide x d)
  (let* ((digits (number->vector x)))
    (divide-digits digits (vector-length digits) d 0 0)))

; is 1/b + 1/c = p/q for some b and c? For each b, c is num/den, where num = q * b
; and den = p * b - q. Only b with den up to most are tried
(define (pair? p q num den most)
  (if (< most den)
      #f
      (if (= (vector-ref (divide num den) 1) 0)
          #t
          (pair? p q (+ num q) (+ den p) most))))

; the same, from the first b with den above 0
(define (any-pair? p q most)
  (let* ((parts (divide q p))
         (b (+ (vector-ref parts 0) 1)))
    (pair? p q (multiply q b) (- p (vector-ref parts 1)) most)))

; is 4/n = 1/a + 1/b + 1/c for some b and c, for this a, up to n, or a later one?
; What is left of 4/n after 1/a is p/q, where p = 4 * a - n and q = n * a
(define (any-sum? n a p q most)
  (if (< n a)
      #f
      (if (if (< 0 p) (any-pair? p q most) #f)
          #t
          (any-sum? n (+ a 1) (+ p 4) (+ q n) most))))

; is 4 * a * b * c = n * (b * c + a * c + a * b)?
(define (sum? n a b c)
  (if (< 0 a)
      (if (< 0 b)
          (if (< 0 c)
              (let* ((ab (multiply a b)))
                (= (multiply 4 (multiply ab c))
                   (multiply n (+ (multiply (+ a b) c) ab))))
              #f)
          #f)
      #f))

; #t if the answer is right for n. There is hardly ever no sum, and a short search
; almost always finds one
(define (right? n answer)
  (if (= (vector-length answer) 3)
      (sum? n (vector-ref answer 0) (vector-ref answer 1) (vector-ref answer 2))
      (if (= (vector-length answer) 0)
          (if (any-sum? n 1 (- 4 n) n 1000)
              #f
              (if (any-sum? n 1 (- 4 n) n (multiply n n))
                  #f
                  #t))
          #f)))"
end BetterBound.Problems.ErdosStraus
