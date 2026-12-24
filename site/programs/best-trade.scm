; Better Bound, best-trade: the problem's reference program.
; The problem's starting record is 10016010 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 2:
;   (write (best-trade (vector 1 0 1 1 0)))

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

(define (best-trade days)
  (define n (vector-length days))
  (define buy 0)
  (define day 0)
  (define up 0)
  (define one 1)
  (define gain 0)
  (define best 0)
  (define (follow)
    (if (not (= day n))
        (begin
          (set! up (vector-ref days day))
          (if (= up one)
              (begin
                (if (= gain best)
                    (set! best (+ best 1)))
                (set! gain (+ gain 1)))
              (set! gain (- gain 1)))
          (set! day (+ day 1))
          (follow))))
  (define (try)
    (if (not (= buy n))
        (begin
          (set! day buy)
          (set! gain 0)
          (follow)
          (set! buy (+ buy 1))
          (try))))
  (try)
  best)

