; Better Bound, greatest-common-divisor: the problem's reference program.
; The problem's starting record is 1114495 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 6:
;   (write (greatest-common-divisor (vector 0 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 1 0 0 0 0 0 0 0 0 0 0 0)))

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

(define (greatest-common-divisor row)
  (define zero 0)
  (define sixteen 16)
  (define pos 0)
  (define k 0)
  (define bit 0)
  (define digits 0)
  (define a 0)
  (define b 0)
  (define x 0)
  (define y 0)
  (define (fetch)
    (if (not (= k sixteen))
        (begin
          (set! bit (vector-ref row pos))
          (vector-set! digits k bit)
          (set! k (+ k 1))
          (set! pos (+ pos 1))
          (fetch))))
  (define (take)
    (if (not (= x zero))
        (if (not (= y zero))
            (begin
              (set! x (- x 1))
              (set! y (- y 1))
              (take)))))
  (define (reduce)
    (if (not (= a zero))
        (if (not (= b zero))
            (begin
              (set! x a)
              (set! y b)
              (take)
              (if (= x zero)
                  (set! b y)
                  (set! a x))
              (reduce)))))
  (set! digits (make-vector sixteen 0))
  (fetch)
  (set! a (vector->number digits))
  (set! k 0)
  (fetch)
  (set! b (vector->number digits))
  (reduce)
  (if (= a zero)
      (set! a b))
  a)

