; Better Bound, prime: the problem's reference program.
; The problem's starting record is 12000024000026 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (prime 97))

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

(define (prime n)
  (define d 2)
  (define left 0)
  (define count 0)
  (define zero 0)
  (define one 1)
  (define answer 0)
  (define (count-down)
    (if (not (= left zero))
        (begin
          (set! left (- left 1))
          (set! count (- count 1))
          (if (= count zero)
              (set! count d))
          (count-down))))
  (define (try-divisors)
    (if (= d n)
        (set! answer 1)
        (begin
          (set! left n)
          (set! count d)
          (count-down)
          (if (not (= count d))
              (begin
                (set! d (+ d 1))
                (try-divisors))))))
  (if (not (= n zero))
      (if (not (= n one))
          (try-divisors)))
  answer)

