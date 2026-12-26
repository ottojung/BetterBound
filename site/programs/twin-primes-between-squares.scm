; Better Bound, twin-primes-between-squares: the problem's reference program.
; The problem's starting record is 26576884887180322482023131034105 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #t:
;   (write (twin-primes-between-squares 3))

(define (vector->number v)
  (let loop ((i (- (vector-length v) 1)) (n 0))
    (if (< i 0)
        n
        (loop (- i 1)
              (+ n n (let ((b (vector-ref v i)))
                       (if (eq? b #t) 1 (if (eq? b #f) 0 (vector-ref v -1)))))))))

(define (number->vector n)
  (if (< n 0)
      (vector-ref (vector) n)
      (let count ((m n) (k 0))
        (if (= m 0)
            (let ((v (make-vector k #f)))
              (let fill ((m n) (i 0))
                (if (= m 0)
                    v
                    (begin
                      (if (= (remainder m 2) 1) (vector-set! v i #t))
                      (fill (quotient m 2) (+ i 1))))))
            (count (quotient m 2) (+ k 1))))))

(define (divides? d n) (if (< n d) (= n 0) (divides? d (- n d))))

(define (prime? x d last prime)
  (if (< last d) prime (prime? x (+ d 1) last (if (divides? d x) #f prime))))

(define (multiply a b product)
  (if (= b 0) product (multiply a (- b 1) (+ product a))))

(define (look x left n before earlier found)
  (if (= left 0)
      found
      (let* ((prime (prime? x 2 n #t)))
        (look (+ x 1)
              (- left 1)
              n
              prime
              before
              (if prime (if earlier #t found) found)))))

(define (twin-primes-between-squares n)
  (look (+ (multiply n n 0) 1) (+ n n) n #f #f #f))
