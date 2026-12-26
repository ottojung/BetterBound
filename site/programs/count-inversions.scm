; Better Bound, count-inversions: the problem's reference program.
; The problem's starting record is 69504145 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints 2:
;   (write (count-inversions (vector 3 1 2)))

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

(define (smaller n xs i count)
  (if (= i (vector-length xs))
      count
      (smaller n xs (+ i 1) (if (< (vector-ref xs i) n) (+ count 1) count))))

(define (scan xs i count)
  (if (= i (vector-length xs))
      count
      (scan xs (+ i 1) (+ count (smaller (vector-ref xs i) xs (+ i 1) 0)))))

(define (count-inversions xs) (scan xs 0 0))
