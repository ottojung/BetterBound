; Better Bound, fibonacci-last-digit: the problem's reference program.
; The problem's starting record is 72009 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 3:
;   (write (fibonacci-last-digit 7))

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

(define (fibonacci-last-digit n)
  (define zero 0)
  (define ten 10)
  (define this 0)
  (define next 1)
  (define sum 0)
  (define left 0)
  (define (add)
    (if (not (= left zero))
        (begin
          (set! sum (+ sum 1))
          (if (= sum ten)
              (set! sum 0))
          (set! left (- left 1))
          (add))))
  (define (walk)
    (if (not (= n zero))
        (begin
          (set! sum this)
          (set! left next)
          (add)
          (set! this next)
          (set! next sum)
          (set! n (- n 1))
          (walk))))
  (walk)
  this)

