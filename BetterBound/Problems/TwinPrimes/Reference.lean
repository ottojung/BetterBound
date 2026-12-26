import BetterBound.Reader
import BetterBound.Problems.TwinPrimes.Task
namespace BetterBound.Problems.TwinPrimes

/-- The reference program. -/
def reference : Program := scheme! "
; does d divide x? Take d away until less than d is left
(define (divides? d x)
  (if (< x d)
      (= x 0)
      (divides? d (- x d))))

; does no number from d to last divide x?
(define (prime? x d last prime)
  (if (< last d)
      prime
      (prime? x (+ d 1) last (if (divides? d x) #f prime))))

(define (multiply a b product)
  (if (= b 0)
      product
      (multiply a (- b 1) (+ product a))))

; test x and the numbers after it. before and earlier say whether x - 1 and x - 2 are prime
(define (look x left n before earlier found)
  (if (= left 0)
      found
      (let* ((prime (prime? x 2 n #t)))
        (look (+ x 1) (- left 1) n prime before
              (if prime (if earlier #t found) found)))))

(define (twin-primes-between-squares n)
  (look (+ (multiply n n 0) 1) (+ n n) n #f #f #f))"
end BetterBound.Problems.TwinPrimes
