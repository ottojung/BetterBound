; Better Bound, three-sat: the problem's reference program.
; The problem's starting record is 2400658 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #t:
;   (write (three-sat (vector (vector 3 -7 12) (vector -3 -3 5))))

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

(define (holds? statement choice)
  (if (< 0 statement)
      (vector-ref choice (- statement 1))
      (if (vector-ref choice (- -1 statement)) #f #t)))

(define (met? condition choice)
  (if (holds? (vector-ref condition 0) choice)
      #t
      (if (holds? (vector-ref condition 1) choice)
          #t
          (holds? (vector-ref condition 2) choice))))

(define (all-met? conditions i choice)
  (if (= i (vector-length conditions))
      #t
      (if (met? (vector-ref conditions i) choice)
          (all-met? conditions (+ i 1) choice)
          #f)))

(define (try conditions number)
  (if (= number 8192)
      #f
      (if (all-met? conditions 0 (number->vector number))
          #t
          (try conditions (+ number 1)))))

(define (three-sat conditions) (try conditions 4096))
