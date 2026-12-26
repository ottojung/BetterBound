; Better Bound, sort-bytes-low-memory: the problem's reference program.
; The problem's starting record is 310155014 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints #(1 1 0 0 0 0 0 0 1 0 1 1 0 0 1 0 0 0 0 1 0 0 1 1):
;   (write (sort-bytes (vector 0 0 0 1 0 0 1 1 1 1 0 0 0 0 0 0 1 0 1 1 0 0 1 0)))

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

(define (sort-bytes xs)
  (define len (vector-length xs))
  (define next 0)
  (define mover 0)
  (define after 0)
  (define one 1)
  (define bigger 0)
  (define i 0)
  (define j 0)
  (define bit-a 0)
  (define bit-b 0)
  (define zero 0)
  (define (compare-loop)
    (if (not (= i mover))
        (begin
          (set! i (- i 1))
          (set! j (- j 1))
          (set! bit-a (vector-ref xs i))
          (set! bit-b (vector-ref xs j))
          (if (= bit-a bit-b)
              (compare-loop)
              (set! bigger bit-a)))))
  (define (compare)
    (set! i after)
    (set! j after)
    (set! j (+ j 8))
    (set! bigger 0)
    (compare-loop))
  (define (swap-loop)
    (if (not (= i after))
        (begin
          (set! bit-a (vector-ref xs i))
          (set! bit-b (vector-ref xs j))
          (vector-set! xs i bit-b)
          (vector-set! xs j bit-a)
          (set! i (+ i 1))
          (set! j (+ j 1))
          (swap-loop))))
  (define (swap)
    (set! i mover)
    (set! j after)
    (swap-loop)
    (set! mover after)
    (set! after (+ after 8)))
  (define (bubble)
    (if (not (= after len))
        (begin
          (compare)
          (if (= bigger one)
              (swap)
              (begin
                (set! mover after)
                (set! after (+ after 8))))
          (bubble))))
  (define (passes)
    (if (not (= next zero))
        (begin
          (set! next (- next 8))
          (set! mover zero)
          (set! after mover)
          (set! after (+ after 8))
          (bubble)
          (passes))))
  (set! next len)
  (passes)
  xs)

