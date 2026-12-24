; Better Bound, sum-of-three-squares: the problem's reference program.
; The problem's starting record is 88000000158000000080 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (sum-of-three-squares 14))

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

(define (sum-of-three-squares n)
  (define zero 0)
  (define odd-a 1)
  (define rest 0)
  (define odd-b 1)
  (define left 0)
  (define odd-c 1)
  (define k 0)
  (define found 0)
  (define (take)
    (if (not (= k zero))
        (if (not (= left zero))
            (begin
              (set! left (- left 1))
              (set! k (- k 1))
              (take)))))
  (define (third)
    (if (= left zero)
        (set! found 1)
        (begin
          (set! k odd-c)
          (take)
          (set! odd-c (+ odd-c 2))
          (if (= k zero)
              (third)))))
  (define (second)
    (set! left rest)
    (set! odd-c 1)
    (third)
    (set! left rest)
    (set! k odd-b)
    (take)
    (if (= k zero)
        (begin
          (set! rest left)
          (set! odd-b (+ odd-b 2))
          (second))))
  (define (first)
    (set! rest n)
    (set! odd-b 1)
    (second)
    (set! left n)
    (set! k odd-a)
    (take)
    (if (= k zero)
        (begin
          (set! n left)
          (set! odd-a (+ odd-a 2))
          (first))))
  (first)
  found)

