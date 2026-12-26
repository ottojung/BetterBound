; Better Bound, count-inversions: the problem's reference program.
; The problem's starting record is 1098549035 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (count-inversions (vector 1 0 1 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 1 0 0 0 0 0 1 0 0 0 0 0 0 0)))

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

(define (count-inversions row)
  (define len (vector-length row))
  (define eight 8)
  (define pos 0)
  (define k 0)
  (define bit 0)
  (define digits 0)
  (define first 0)
  (define later 0)
  (define count 0)
  (define next 0)
  (define pairs 0)
  (define (fetch)
    (if (not (= k eight))
        (begin
          (set! bit (vector-ref row pos))
          (vector-set! digits k bit)
          (set! k (+ k 1))
          (set! pos (+ pos 1))
          (fetch))))
  (define (compare)
    (if (not (= count first))
        (if (= count later)
            (set! pairs (+ pairs 1))
            (begin
              (set! count (+ count 1))
              (compare)))))
  (define (each-later)
    (if (not (= pos len))
        (begin
          (set! k 0)
          (fetch)
          (set! later (vector->number digits))
          (set! count 0)
          (compare)
          (each-later))))
  (define (each-first)
    (if (not (= next len))
        (begin
          (set! pos next)
          (set! k 0)
          (fetch)
          (set! first (vector->number digits))
          (set! next pos)
          (each-later)
          (each-first))))
  (set! digits (make-vector eight 0))
  (each-first)
  pairs)

