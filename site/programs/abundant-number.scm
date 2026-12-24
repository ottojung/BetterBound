; Better Bound, abundant-number: the problem's reference program.
; The problem's starting record is 200002200015 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (abundant-number 12))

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

(define (abundant-number n)
  (define zero 0)
  (define d 0)
  (define m 0)
  (define count 0)
  (define sum 0)
  (define answer 0)
  (define (divide)
    (if (not (= m n))
        (begin
          (set! m (+ m 1))
          (set! count (+ count 1))
          (if (= count d)
              (set! count 0))
          (divide))))
  (define (add)
    (if (not (= count d))
        (begin
          (if (= sum n)
              (set! answer 1))
          (set! count (+ count 1))
          (set! sum (+ sum 1))
          (add))))
  (define (try)
    (set! d (+ d 1))
    (if (not (= d n))
        (begin
          (set! m 0)
          (set! count 0)
          (divide)
          (if (= count zero)
              (add))
          (try))))
  (if (not (= n zero))
      (try))
  answer)

