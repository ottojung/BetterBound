; Better Bound, collatz: the problem's reference program.
; The problem's starting record is 68 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (collatz 6))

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

(define (collatz n)
  (define m n)
  (define h 0)
  (define zero 0)
  (define one 1)
  (define answer 1)
  (define (halve)
    (if (not (= m zero))
        (if (not (= m one))
            (begin
              (set! m (- m 2))
              (set! h (+ h 1))
              (halve)))))
  (define (grow)
    (if (not (= h zero))
        (begin
          (set! h (- h 1))
          (set! n (+ n 6))
          (grow))))
  (define (follow)
    (if (not (= n one))
        (begin
          (set! m n)
          (set! h zero)
          (halve)
          (if (= m zero)
              (set! n h)
              (begin
                (set! n 4)
                (grow)))
          (follow))))
  (follow)
  answer)

