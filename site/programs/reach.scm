; Better Bound, reach: the problem's reference program.
; The problem's starting record is 199913 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (reach (vector 1 1 1 0 0 1 0 0 0 1 0 0 0)))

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

(define (reach row)
  (define v 0)
  (define bit 0)
  (define one 1)
  (define zero 0)
  (define seen 0)
  (define left 0)
  (define i 0)
  (define j 0)
  (define pos 0)
  (define from 0)
  (define road 0)
  (define last 0)
  (define answer 0)
  (define (count)
    (set! bit (vector-ref row v))
    (if (= bit one)
        (begin
          (set! v (+ v 1))
          (count))))
  (define (columns)
    (if (not (= j v))
        (begin
          (if (= from one)
              (begin
                (set! road (vector-ref row pos))
                (if (= road one)
                    (vector-set! seen j one))))
          (set! j (+ j 1))
          (set! pos (+ pos 1))
          (columns))))
  (define (rows)
    (if (not (= i v))
        (begin
          (set! from (vector-ref seen i))
          (set! j 0)
          (columns)
          (set! i (+ i 1))
          (rows))))
  (define (sweeps)
    (if (not (= left zero))
        (begin
          (set! left (- left 1))
          (set! i 0)
          (set! pos (+ v 1))
          (rows)
          (sweeps))))
  (count)
  (set! seen (make-vector v 0))
  (vector-set! seen zero one)
  (set! left v)
  (sweeps)
  (set! last (- v 1))
  (set! answer (vector-ref seen last))
  answer)

