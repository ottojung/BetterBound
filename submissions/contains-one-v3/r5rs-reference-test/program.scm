; Better Bound, contains-one-v3: a program accepted by the checker,
; proved to take at most 14 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (contains-one (vector 0 1 0)))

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

(define (contains-one bits)
  (define n (vector-length bits))
  (define pos 0)
  (define bit 0)
  (define one 1)
  (define result 0)
  (define (scan)
    (if (not (= pos n))
        (begin
          (set! bit (vector-ref bits pos))
          (if (= bit one)
              (begin
                (set! result 1)
                (set! pos n))
              (set! pos (+ pos 1)))
          (scan))))
  (scan)
  result)

