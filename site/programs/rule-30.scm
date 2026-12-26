; Better Bound, rule-30: the problem's reference program.
; The problem's starting record is 4303158311624 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #t:
;   (write (rule-30 3))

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
