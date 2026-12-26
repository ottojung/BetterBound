; A second test of the way in, wrong on purpose.
; Better Bound, count-ones: the problem's reference program.
; The problem's starting record is 56 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 3:
;   (write (count-ones (vector 1 0 1 1 0 0 0 0)))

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

(define (count-ones row)
  (define end 8)
  (define one 1)
  (define pos 0)
  (define bit 0)
  (define count 1)
  (define (look)
    (if (not (= pos end))
        (begin
          (set! bit (vector-ref row pos))
          (if (= bit one)
              (set! count (+ count 1)))
          (set! pos (+ pos 1))
          (look))))
  (look)
  count)

