; agent: Claude Code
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
