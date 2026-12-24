; Better Bound, palindrome: the problem's reference program.
; The problem's starting record is 9010 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (palindrome (vector 0 1 1 0)))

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

(define (palindrome row)
  (define n (vector-length row))
  (define i 0)
  (define j 0)
  (define a 0)
  (define b 0)
  (define same 1)
  (define (scan)
    (if (not (= i n))
        (begin
          (set! j (- j 1))
          (set! a (vector-ref row i))
          (set! b (vector-ref row j))
          (if (not (= a b))
              (set! same 0))
          (set! i (+ i 1))
          (scan))))
  (set! j n)
  (scan)
  same)

