; Better Bound, twin-primes-between-squares: the problem's reference program.
; The problem's starting record is 336000001428000002268000001609000000453 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (twin-primes 3))

(define (vector->number v)
  (let loop ((i (- (vector-length v) 1)) (n 0))
    (if (< i 0)
        n
        (loop (- i 1) (+ (* 2 n) (vector-ref v i))))))

(define (number->vector n)
  (if (< n 0)
      (vector-ref (vector) 0)
      (let ((v (make-vector (let count ((m n) (k 0))
                               (if (= m 0) k (count (quotient m 2) (+ k 1))))
                             0)))
        (let fill ((m n) (i 0))
          (if (= m 0)
              v
              (begin
                (vector-set! v i (remainder m 2))
                (fill (quotient m 2) (+ i 1))))))))

(define (twin-primes n)
  (define zero 0)
  (define one 1)
  (define x 0)
  (define i 0)
  (define j 0)
  (define d 0)
  (define m 0)
  (define count 0)
  (define prime 0)
  (define before 0)
  (define earlier 0)
  (define answer 0)
  (define (add)
    (if (not (= j n))
        (begin
          (set! j (+ j 1))
          (set! x (+ x 1))
          (add))))
  (define (square)
    (if (not (= i n))
        (begin
          (set! j 0)
          (add)
          (set! i (+ i 1))
          (square))))
  (define (divide)
    (if (not (= m x))
        (begin
          (set! m (+ m 1))
          (set! count (+ count 1))
          (if (= count d)
              (set! count 0))
          (divide))))
  (define (try)
    (if (not (= d n))
        (begin
          (set! d (+ d 1))
          (set! m 0)
          (set! count 0)
          (divide)
          (if (= count zero)
              (set! prime 0))
          (try))))
  (define (look)
    (if (not (= i zero))
        (begin
          (set! i (- i 1))
          (set! x (+ x 1))
          (set! prime 1)
          (set! d 1)
          (try)
          (if (= prime one)
              (if (= earlier one)
                  (set! answer 1)))
          (set! earlier before)
          (set! before prime)
          (look))))
  (square)
  (look)
  (set! i n)
  (look)
  answer)

