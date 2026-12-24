; Better Bound, josephus: the problem's reference program.
; The problem's starting record is 7998 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 3:
;   (write (josephus 5))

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

(define (josephus n)
  (define people 1)
  (define place 0)
  (define (grow)
    (if (not (= people n))
        (begin
          (set! people (+ people 1))
          (set! place (+ place 2))
          (if (= place people)
              (set! place 0))
          (grow))))
  (grow)
  (set! place (+ place 1))
  place)

