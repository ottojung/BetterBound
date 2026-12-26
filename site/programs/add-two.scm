; Better Bound, add-two: the problem's reference program.
; The problem's starting record is 48 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 13:
;   (write (add-two (vector 0 1 0 1 1 1 0 0)))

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

(define (add-two row)
  (define one 1)
  (define bit 0)
  (define sum 0)
  (define (read cell)
    (set! bit (vector-ref row cell)))
  (read 0)
  (if (= bit one)
      (set! sum (+ sum 1)))
  (read 1)
  (if (= bit one)
      (set! sum (+ sum 2)))
  (read 2)
  (if (= bit one)
      (set! sum (+ sum 4)))
  (read 3)
  (if (= bit one)
      (set! sum (+ sum 8)))
  (read 4)
  (if (= bit one)
      (set! sum (+ sum 1)))
  (read 5)
  (if (= bit one)
      (set! sum (+ sum 2)))
  (read 6)
  (if (= bit one)
      (set! sum (+ sum 4)))
  (read 7)
  (if (= bit one)
      (set! sum (+ sum 8)))
  sum)

