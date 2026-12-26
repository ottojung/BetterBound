; Better Bound, three-friends: the problem's reference program.
; The problem's starting record is 329144 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (three-friends (vector 1 1 1 1 0 0 1 1 0 1 0 1 0 1 1 0 0 0 0 0 0)))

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

(define (three-friends row)
  (define v 0)
  (define bit 0)
  (define one 1)
  (define a 0)
  (define b 0)
  (define c 0)
  (define row-a 0)
  (define a-b 0)
  (define a-c 0)
  (define b-c 0)
  (define known 0)
  (define found 0)
  (define (count)
    (set! bit (vector-ref row v))
    (if (= bit one)
        (begin
          (set! v (+ v 1))
          (count))))
  (define (third)
    (if (not (= c v))
        (begin
          (if (= known one)
              (begin
                (set! bit (vector-ref row a-c))
                (if (= bit one)
                    (begin
                      (set! bit (vector-ref row b-c))
                      (if (= bit one)
                          (set! found 1))))))
          (set! c (+ c 1))
          (set! a-c (+ a-c 1))
          (set! b-c (+ b-c 1))
          (third))))
  (define (second)
    (if (not (= b v))
        (begin
          (set! known (vector-ref row a-b))
          (set! c 0)
          (set! a-c row-a)
          (third)
          (set! b (+ b 1))
          (set! a-b (+ a-b 1))
          (second))))
  (define (first)
    (if (not (= a v))
        (begin
          (set! b 0)
          (set! b-c (+ v 1))
          (second)
          (set! row-a a-b)
          (set! a (+ a 1))
          (first))))
  (count)
  (set! a-b (+ v 1))
  (set! row-a a-b)
  (first)
  found)

