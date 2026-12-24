; Better Bound, sort-four: the problem's reference program.
; The problem's starting record is 8855/64 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints #(0 0 1 0 0 1 1 1):
;   (write (sort-four (vector 1 1 0 1 1 0 0 0)))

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

(define (sort-four row)
  (define q 0)
  (define hi-a 0)
  (define hi-b 0)
  (define a 0)
  (define b 0)
  (define bigger 0)
  (define one 1)
  (define (exchange pos)
    (set! q (+ pos 2))
    (set! hi-a (+ pos 1))
    (set! hi-b (+ pos 3))
    (set! a (vector-ref row hi-a))
    (set! b (vector-ref row hi-b))
    (set! bigger 0)
    (if (= a b)
        (begin
          (set! a (vector-ref row pos))
          (set! b (vector-ref row q))
          (if (not (= a b))
              (set! bigger a)))
        (set! bigger a))
    (if (= bigger one)
        (begin
          (set! a (vector-ref row pos))
          (set! b (vector-ref row q))
          (vector-set! row pos b)
          (vector-set! row q a)
          (set! a (vector-ref row hi-a))
          (set! b (vector-ref row hi-b))
          (vector-set! row hi-a b)
          (vector-set! row hi-b a))))
  (exchange 0)
  (exchange 2)
  (exchange 4)
  (exchange 0)
  (exchange 2)
  (exchange 0)
  row)

