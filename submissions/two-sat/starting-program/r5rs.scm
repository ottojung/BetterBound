; Better Bound, two-sat: a program accepted by the checker,
; proved to take at most 2714573664 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #t:
;   (write (two-sat (vector (vector 1 -2) (vector 2 2) (vector -1 2))))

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

(define (follow seen from to)
  (if (vector-ref seen from) (vector-set! seen to #t)))

(define (look conditions seen n k)
  (if (< k n)
      (let* ((condition (vector-ref conditions k))
             (a (vector-ref condition 0))
             (b (vector-ref condition 1)))
        (follow seen (- n a) (+ n b))
        (follow seen (- n b) (+ n a))
        (look conditions seen n (+ k 1)))))

(define (rounds conditions seen n left)
  (if (< 0 left)
      (begin (look conditions seen n 0) (rounds conditions seen n (- left 1)))))

(define (forces? conditions n from to)
  (let* ((seen (make-vector (+ (+ n n) 1) #f)))
    (vector-set! seen from #t)
    (rounds conditions seen n (+ (+ n n) 1))
    (vector-ref seen to)))

(define (try conditions n v)
  (if (= v 0)
      #t
      (if (forces? conditions n (- n v) (+ n v))
          (if (forces? conditions n (+ n v) (- n v)) #f (try conditions n (- v 1)))
          (try conditions n (- v 1)))))

(define (two-sat conditions)
  (let* ((n (vector-length conditions))) (try conditions n n)))
