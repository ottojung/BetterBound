; Better Bound, repeated-number-in-place: the problem's reference program.
; The problem's starting record is 1517563 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (repeated-number (vector 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0)))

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

(define (repeated-number row)
  (define len (vector-length row))
  (define one 1)
  (define first 0)
  (define after 0)
  (define p 0)
  (define q 0)
  (define a 0)
  (define b 0)
  (define same 0)
  (define found 0)
  (define (compare)
    (if (not (= p after))
        (begin
          (set! a (vector-ref row p))
          (set! b (vector-ref row q))
          (if (not (= a b))
              (set! same 0))
          (set! p (+ p 1))
          (set! q (+ q 1))
          (compare))))
  (define (each-later)
    (if (not (= q len))
        (begin
          (set! p first)
          (set! same 1)
          (compare)
          (if (= same one)
              (set! found 1))
          (each-later))))
  (define (each-first)
    (if (not (= first len))
        (begin
          (set! after (+ first 16))
          (set! q after)
          (each-later)
          (set! first after)
          (each-first))))
  (each-first)
  found)

