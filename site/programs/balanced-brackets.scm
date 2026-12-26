; Better Bound, balanced-brackets: the problem's reference program.
; The problem's starting record is 9013 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (balanced-brackets (vector 1 1 0 1 0 0)))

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

(define (balanced-brackets row)
  (define n (vector-length row))
  (define pos 0)
  (define bracket 0)
  (define open 0)
  (define zero 0)
  (define one 1)
  (define good 1)
  (define (scan)
    (if (not (= pos n))
        (begin
          (set! bracket (vector-ref row pos))
          (if (= bracket one)
              (set! open (+ open 1))
              (if (= open zero)
                  (set! good 0)
                  (set! open (- open 1))))
          (set! pos (+ pos 1))
          (scan))))
  (scan)
  (if (not (= open zero))
      (set! good 0))
  good)

