; Better Bound, fewest-coins: the problem's reference program.
; The problem's starting record is 5800 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 2:
;   (write (fewest-coins 30))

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

(define (fewest-coins cents)
  (define zero 0)
  (define coins 0)
  (define left 0)
  (define k 0)
  (define (take)
    (if (not (= k zero))
        (if (not (= left zero))
            (begin
              (set! left (- left 1))
              (set! k (- k 1))
              (take)))))
  (define (pay coin)
    (set! left cents)
    (set! k coin)
    (take)
    (if (= k zero)
        (begin
          (set! cents left)
          (set! coins (+ coins 1))
          (pay coin))))
  (pay 25)
  (pay 10)
  (pay 5)
  (pay 1)
  coins)

