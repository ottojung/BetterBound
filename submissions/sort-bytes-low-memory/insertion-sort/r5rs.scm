; Better Bound, sort-bytes-low-memory: a program accepted by the checker,
; proved to take at most 17822318 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #(3 77 200):
;   (write (sort-bytes (vector 200 3 77)))

(define (vector->number v)
  (let loop ((i (- (vector-length v) 1)) (n 0))
    (if (< i 0)
        n
        (loop (- i 1)
              (+ n n (let ((b (vector-ref v i)))
                       (if (eq? b #t) 1 (if (eq? b #f) 0 (vector-ref v -1)))))))))

(define (number->vector n)
  (if (< n 0)
      (vector-ref (vector) n)
      (let count ((m n) (k 0))
        (if (= m 0)
            (let ((v (make-vector k #f)))
              (let fill ((m n) (i 0))
                (if (= m 0)
                    v
                    (begin
                      (if (= (remainder m 2) 1) (vector-set! v i #t))
                      (fill (quotient m 2) (+ i 1))))))
            (count (quotient m 2) (+ k 1))))))

; Places 0 to i - 1 are in order, and place i is free. Move the numbers larger
; than x one place on and put x where it belongs. The number at place 0 is not
; larger than x, so the search stops there at the latest.
(define (insert xs i x)
  (let* ((j (- i 1))
         (y (vector-ref xs j)))
    (if (< x y)
        (begin
          (vector-set! xs i y)
          (insert xs j x))
        (vector-set! xs i x))))

; put the numbers from place i on where they belong among those before them
(define (insert-all xs i)
  (if (< i (vector-length xs))
      (let* ((x (vector-ref xs i))
             (smallest (vector-ref xs 0)))
        (if (< x smallest)
            ; x goes to the front, and the number from there is inserted
            (begin
              (vector-set! xs 0 x)
              (insert xs i smallest))
            (insert xs i x))
        (insert-all xs (+ i 1)))
      xs))

(define (sort-bytes xs)
  (insert-all xs 1))
