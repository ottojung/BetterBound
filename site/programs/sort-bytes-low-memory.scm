; Better Bound, sort-bytes-low-memory: the problem's reference program.
; The problem's starting record is 162932420 steps on average.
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

(define (swap xs i j)
  (let* ((x (vector-ref xs i)))
    (vector-set! xs i (vector-ref xs j))
    (vector-set! xs j x)))

(define (pass xs i)
  (if (< 0 i)
      (begin
        (if (< (vector-ref xs i) (vector-ref xs (- i 1))) (swap xs (- i 1) i))
        (pass xs (- i 1)))))

(define (passes xs left)
  (if (= left 0)
      xs
      (begin (pass xs (- (vector-length xs) 1)) (passes xs (- left 1)))))

(define (sort-bytes xs) (passes xs (vector-length xs)))
