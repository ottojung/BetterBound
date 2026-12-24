; Better Bound, repair-bit: the problem's reference program.
; The problem's starting record is 1273/16 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints #(1 1 1 0 0 0 0):
;   (write (repair-bit (vector 1 1 1 0 0 1 0)))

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

(define (repair-bit row)
  (define zero 0)
  (define one 1)
  (define wrong 0)
  (define odd 0)
  (define bit 0)
  (define (count cell)
    (set! bit (vector-ref row cell))
    (if (= bit one)
        (if (= odd one)
            (set! odd 0)
            (set! odd 1))))
  (count 0)
  (count 2)
  (count 4)
  (count 6)
  (if (= odd one)
      (set! wrong (+ wrong 1)))
  (set! odd 0)
  (count 1)
  (count 2)
  (count 5)
  (count 6)
  (if (= odd one)
      (set! wrong (+ wrong 2)))
  (set! odd 0)
  (count 3)
  (count 4)
  (count 5)
  (count 6)
  (if (= odd one)
      (set! wrong (+ wrong 4)))
  (if (not (= wrong zero))
      (begin
        (set! wrong (- wrong 1))
        (set! bit (vector-ref row wrong))
        (if (= bit one)
            (vector-set! row wrong zero)
            (vector-set! row wrong one))))
  row)

