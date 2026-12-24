; Better Bound, rule-30: the problem's reference program.
; The problem's starting record is 520005800030 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (rule-30 3))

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

(define (rule-30 n)
  (define zero 0)
  (define one 1)
  (define width 3)
  (define k 0)
  (define cells 0)
  (define last 0)
  (define pos 0)
  (define left 0)
  (define here 0)
  (define right 0)
  (define (measure)
    (if (not (= k n))
        (begin
          (set! k (+ k 1))
          (set! width (+ width 2))
          (measure))))
  (define (sweep)
    (if (not (= pos last))
        (begin
          (set! right (+ pos 1))
          (set! right (vector-ref cells right))
          (if (= here one)
              (if (= left one)
                  (vector-set! cells pos zero)
                  (vector-set! cells pos one))
              (if (= left right)
                  (vector-set! cells pos zero)
                  (vector-set! cells pos one)))
          (set! left here)
          (set! here right)
          (set! pos (+ pos 1))
          (sweep))))
  (define (play)
    (if (not (= k zero))
        (begin
          (set! k (- k 1))
          (set! left 0)
          (set! pos 1)
          (set! here (vector-ref cells pos))
          (sweep)
          (play))))
  (measure)
  (set! cells (make-vector width 0))
  (set! last (- width 1))
  (set! pos (+ n 1))
  (vector-set! cells pos one)
  (play)
  (set! pos (+ n 1))
  (set! here (vector-ref cells pos))
  here)

