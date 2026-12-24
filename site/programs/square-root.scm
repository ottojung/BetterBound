; Better Bound, square-root: the problem's reference program.
; The problem's starting record is 14000012 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 4:
;   (write (square-root 20))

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

(define (square-root n)
  (define zero 0)
  (define root 0)
  (define odd 1)
  (define k 0)
  (define (take)
    (if (not (= k zero))
        (if (not (= n zero))
            (begin
              (set! n (- n 1))
              (set! k (- k 1))
              (take)))))
  (define (climb)
    (set! k odd)
    (take)
    (if (= k zero)
        (begin
          (set! root (+ root 1))
          (set! odd (+ odd 2))
          (climb))))
  (climb)
  root)

