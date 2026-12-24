; Better Bound, three-in-a-row: the problem's reference program.
; The problem's starting record is 65 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (three-in-a-row (vector 1 0 0  0 1 0  0 0 1)))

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

(define (three-in-a-row board)
  (define one 1)
  (define stone 0)
  (define won 0)
  (define (look a b c)
    (set! stone (vector-ref board a))
    (if (= stone one)
        (begin
          (set! stone (vector-ref board b))
          (if (= stone one)
              (begin
                (set! stone (vector-ref board c))
                (if (= stone one)
                    (set! won 1)))))))
  (look 0 1 2)
  (look 3 4 5)
  (look 6 7 8)
  (look 0 3 6)
  (look 1 4 7)
  (look 2 5 8)
  (look 0 4 8)
  (look 2 4 6)
  won)

