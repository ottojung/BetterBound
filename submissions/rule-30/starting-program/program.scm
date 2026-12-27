(define (turns-black? left here right)
  (if left (if here #f (if right #f #t)) (if here #t right)))

(define (sweep cells i left)
  (if (< (+ i 1) (vector-length cells))
      (let* ((here (vector-ref cells i)))
        (vector-set! cells
                     i
                     (turns-black? left here (vector-ref cells (+ i 1))))
        (sweep cells (+ i 1) here))))

(define (play cells steps)
  (if (< 0 steps) (begin (sweep cells 0 #f) (play cells (- steps 1)))))

(define (rule-30 n)
  (let* ((cells (make-vector (+ (+ n n) 2) #f)))
    (vector-set! cells n #t)
    (play cells n)
    (vector-ref cells n)))
